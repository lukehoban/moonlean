///|
/// Reads the lean4export NDJSON format (version 3.x).
/// See https://github.com/leanprover/lean4export/blob/master/format_ndjson.md
pub suberror ExportError {
  ExportError(String)
}

///|
fn[T] fail(msg : String) -> T raise ExportError {
  raise ExportError(msg)
}

///|
/// A declaration that nael does not support, such as an unsafe one.
pub(all) struct Unsupported {
  line : Int32
  name : String
  constants : Array[String] // the constants it would have added
  reason : String
}

///|
/// An incremental parser: the name, level and expression tables, indexed by
/// the ids in the file. Feed it the export in chunks of any size; each
/// declaration is handed on as soon as its line is complete, so neither the
/// input nor the declarations need to be held in memory.
pub struct Parser {
  priv names : Array[String?]
  priv levels : Array[@kernel.Level?]
  priv exprs : Array[@kernel.Expr?]
  priv tokens : Tokens // for fast_line
  priv carry : Buffer // an unfinished line from the previous chunk
  priv mut line_no : Int32
  priv on_unsupported : ((Unsupported) -> Unit)?
  priv mut unsafe_const : String? // an unsafe constant on the current line
}

///|
/// A new parser. An unsupported declaration (an unsafe one, or one of an
/// unknown kind) is an error, unless on_unsupported is given: then it is
/// skipped and passed to on_unsupported, and parsing continues.
pub fn Parser::new(on_unsupported? : (Unsupported) -> Unit) -> Parser {
  {
    names: [Some("")],
    levels: [Some(Zero)],
    exprs: [],
    tokens: Tokens::new(),
    carry: Buffer(),
    line_no: 0,
    on_unsupported,
    unsafe_const: None,
  }
}

///|
/// Parses an export file and returns its declarations in order.
pub fn parse(text : String) -> Array[@kernel.Decl] raise ExportError {
  parse_bytes(@utf8.encode(text))
}

///|
/// Parses an export file given as UTF-8 and returns its declarations in order.
pub fn parse_bytes(data : Bytes) -> Array[@kernel.Decl] raise ExportError {
  let p = Parser::new()
  let decls = []
  p.feed(data, d => decls.push(d))
  p.finish(d => decls.push(d))
  decls
}

///|
/// Parses the next data[:len] bytes (default: all of data) of the export,
/// calling on_decl with each declaration completed by them. A line may be
/// split across chunks. data is not retained, so its buffer may be reused.
pub fn Parser::feed(
  self : Parser,
  data : Bytes,
  len~ : Int32 = data.length(),
  on_decl : (@kernel.Decl) -> Unit,
) -> Unit raise ExportError {
  let mut start = 0
  if self.carry.length() > 0 {
    let mut end = 0
    while end < len && data[end] != b'\n' {
      end += 1
    }
    self.carry.write_bytesview(data[0:end])
    if end == len {
      return
    }
    let line = self.carry.to_bytes()
    self.carry.reset()
    self.line(line, 0, line.length(), on_decl)
    start = end + 1
  }
  while start < len {
    let mut end = start
    while end < len && data[end] != b'\n' {
      end += 1
    }
    if end == len {
      self.carry.write_bytesview(data[start:len])
      return
    }
    self.line(data, start, end, on_decl)
    start = end + 1
  }
}

///|
/// Parses a last line not ended by a newline, if any.
pub fn Parser::finish(
  self : Parser,
  on_decl : (@kernel.Decl) -> Unit,
) -> Unit raise ExportError {
  if self.carry.length() > 0 {
    let line = self.carry.to_bytes()
    self.carry.reset()
    self.line(line, 0, line.length(), on_decl)
  }
}

///|
/// Parses the line d[s:e].
fn Parser::line(
  self : Parser,
  d : Bytes,
  s : Int32,
  e : Int32,
  on_decl : (@kernel.Decl) -> Unit,
) -> Unit raise ExportError {
  self.line_no += 1
  if s == e || self.fast_line(d, s, e) {
    return
  }
  let n = self.line_no
  let line = @utf8.decode(d[s:e]) catch {
    _ => fail("line \{n}: invalid UTF-8")
  }
  self.unsafe_const = None
  let decl = self.parse_line(@json.parse(line, preserve_number_repr=true)) catch {
    ExportError(msg) => fail("line \{n}: \{msg}")
    e => fail("line \{n}: \{e}")
  }
  if decl is Some(d) {
    if self.unsafe_const is Some(c) {
      self.unsupported({
        line: n,
        name: d.name(),
        constants: d.constants(),
        reason: "\{c} is unsafe: unsafe declarations are not supported",
      }) catch {
        ExportError(msg) => fail("line \{n}: \{msg}")
      }
    } else {
      on_decl(d)
    }
  }
}

///|
/// Skips an unsupported declaration, or fails if that is not allowed.
fn Parser::unsupported(
  self : Parser,
  u : Unsupported,
) -> Unit raise ExportError {
  match self.on_unsupported {
    Some(f) => f(u)
    None => fail(u.reason)
  }
}

///|
/// Each line is an object with an optional id ("in", "il" or "ie") and one
/// key naming its kind, e.g. `{"ie": 5, "app": {"fn": 3, "arg": 4}}`.
fn Parser::parse_line(
  self : Parser,
  j : Json,
) -> @kernel.Decl? raise ExportError {
  guard j is Object(m) else { fail("expected an object") }
  let mut id = None
  let mut kind = None
  for k, v in m {
    match k {
      "in" | "il" | "ie" => id = Some((k, int(v)))
      _ => kind = Some((k, v))
    }
  }
  guard kind is Some((k, v)) else { fail("missing line kind") }
  match id {
    Some(("in", i)) => set(self.names, i, Some(self.parse_name(k, v)))
    Some(("il", i)) => set(self.levels, i, Some(self.parse_level(k, v)))
    Some((_, i)) => set(self.exprs, i, Some(self.parse_expr(k, v)))
    None =>
      if k == "meta" {
        guard at(at(v, "format"), "version") is String(ver) &&
          ver.has_prefix("3.") else {
          fail("unsupported export format version")
        }
      } else if decl_kinds.contains(k) {
        return Some(self.parse_decl(k, v))
      } else {
        let name = self.name(at(v, "name")) catch { _ => "?" }
        self.unsupported({
          line: self.line_no,
          name,
          constants: [name],
          reason: "unknown declaration kind \{k}",
        })
      }
  }
  None
}

///|
/// Field k of object j.
fn at(j : Json, k : String) -> Json raise ExportError {
  guard j is Object(m) && m.get(k) is Some(v) else {
    fail("missing field \{k}")
  }
  v
}

///|
fn flag(j : Json, k : String) -> Bool raise ExportError {
  at(j, k) is True
}

///|
fn string(j : Json) -> String raise ExportError {
  guard j is String(s) else { fail("expected a string") }
  s
}

///|
/// Stores v at index i, growing the table as needed.
fn[T] set(tbl : Array[T?], i : Int32, v : T?) -> Unit {
  while tbl.length() <= i {
    tbl.push(None)
  }
  tbl[i] = v
}

///|
fn int(j : Json) -> Int32 raise ExportError {
  guard j is Number(d, ..) && d == d.to_int().to_double() else {
    fail("expected an integer, got \{j.stringify()}")
  }
  d.to_int()
}

///|
fn[T] lookup(tbl : Array[T?], j : Json, what : String) -> T raise ExportError {
  let i = int(j)
  guard i >= 0 && i < tbl.length() && tbl[i] is Some(v) else {
    fail("unknown \{what} index \{i}")
  }
  v
}

///|
fn Parser::name(self : Parser, j : Json) -> String raise ExportError {
  lookup(self.names, j, "name")
}

///|
fn Parser::level(self : Parser, j : Json) -> @kernel.Level raise ExportError {
  lookup(self.levels, j, "level")
}

///|
fn Parser::expr(self : Parser, j : Json) -> @kernel.Expr raise ExportError {
  lookup(self.exprs, j, "expression")
}

///|
fn[T] Parser::list(
  self : Parser,
  j : Json,
  f : (Parser, Json) -> T raise ExportError,
) -> Array[T] raise ExportError {
  guard j is Array(xs) else { fail("expected an array") }
  xs.map(x => f(self, x))
}

///|
fn join(pre : String, s : String) -> String {
  if pre == "" {
    s
  } else {
    pre + "." + s
  }
}

///|
fn Parser::parse_name(
  self : Parser,
  k : String,
  v : Json,
) -> String raise ExportError {
  let pre = self.name(at(v, "pre"))
  match k {
    "str" => join(pre, string(at(v, "str")))
    // Numeric components can exceed 32 bits, so use the number's text.
    "num" if at(v, "i") is Number(_, repr=Some(i)) => join(pre, i)
    _ => fail("unknown name kind \{k}")
  }
}

///|
fn Parser::parse_level(
  self : Parser,
  k : String,
  v : Json,
) -> @kernel.Level raise ExportError {
  match (k, v) {
    ("succ", l) => Succ(self.level(l))
    ("max", [a, b]) => Max(self.level(a), self.level(b))
    ("imax", [a, b]) => IMax(self.level(a), self.level(b))
    ("param", n) => Param(self.name(n))
    _ => fail("unknown level kind \{k}")
  }
}

///|
fn binder_info(j : Json) -> @kernel.BinderInfo {
  match j {
    "implicit" => Implicit
    "strictImplicit" => StrictImplicit
    "instImplicit" => InstImplicit
    _ => Default
  }
}

///|
fn Parser::parse_expr(
  self : Parser,
  k : String,
  v : Json,
) -> @kernel.Expr raise ExportError {
  match k {
    "bvar" => @kernel.bvar(int(v))
    "sort" => @kernel.sort(self.level(v))
    "const" =>
      @kernel.cnst(
        self.name(at(v, "name")),
        self.list(at(v, "us"), Parser::level),
      )
    "app" => @kernel.app(self.expr(at(v, "fn")), self.expr(at(v, "arg")))
    "lam" | "forallE" => {
      let mk = if k == "lam" { @kernel.lam } else { @kernel.pi }
      mk(
        self.name(at(v, "name")),
        self.expr(at(v, "type")),
        self.expr(at(v, "body")),
        binder_info(at(v, "binderInfo")),
      )
    }
    "letE" =>
      @kernel.let_in(
        self.name(at(v, "name")),
        self.expr(at(v, "type")),
        self.expr(at(v, "value")),
        self.expr(at(v, "body")),
      )
    "proj" =>
      @kernel.proj(
        self.name(at(v, "typeName")),
        int(at(v, "idx")),
        self.expr(at(v, "struct")),
      )
    "natVal" => {
      let s = string(v)
      if s.is_empty() || !s.iter().all(c => c >= '0' && c <= '9') {
        fail("bad natural number literal \{s}")
      }
      @kernel.nat(try! @string.parse_bigint(s))
    }
    "strVal" => @kernel.str(string(v))
    // Metadata has no logical meaning; keep only the wrapped expression.
    "mdata" => self.expr(at(v, "expr"))
    _ => fail("unknown expression kind \{k}")
  }
}

///|
fn Parser::hints(j : Json) -> @kernel.Hints raise ExportError {
  match j {
    "opaque" => OpaqueHint
    "abbrev" => Abbrev
    { "regular": h, .. } => Regular(int(h))
    _ => fail("unknown hints \{j.stringify()}")
  }
}

///|
let decl_kinds : Array[String] = [
  "axiom", "def", "thm", "opaque", "quot", "inductive",
]

///|
fn Parser::parse_decl(
  self : Parser,
  k : String,
  c : Json,
) -> @kernel.Decl raise ExportError {
  match k {
    "axiom" => Single(self.constant(c, Axiom))
    "def" =>
      Single(
        self.constant(
          c,
          Defn(self.expr(at(c, "value")), Parser::hints(at(c, "hints"))),
        ),
      )
    "thm" => Single(self.constant(c, Thm(self.expr(at(c, "value")))))
    "opaque" => Single(self.constant(c, Opaque(self.expr(at(c, "value")))))
    "quot" => {
      let kind : @kernel.QuotKind = match at(c, "kind") {
        "type" => QuotType
        "ctor" => QuotMk
        "lift" => QuotLift
        "ind" => QuotInd
        j => fail("unknown quotient kind \{j.stringify()}")
      }
      Single(self.constant(c, Quot(kind)))
    }
    "inductive" =>
      Inductive(
        self.list(at(c, "types"), Parser::inductive_type),
        self.list(at(c, "ctors"), Parser::ctor),
        self.list(at(c, "recs"), Parser::recursor),
      )
    _ => fail("unknown line kind \{k}")
  }
}

///|
/// The fields shared by every constant: name, levelParams and type.
fn Parser::constant(
  self : Parser,
  c : Json,
  kind : @kernel.ConstKind,
) -> @kernel.ConstantInfo raise ExportError {
  let name = self.name(at(c, "name"))
  if c is Object(m) &&
    (m.get("isUnsafe") is Some(True) || m.get("safety") is Some("unsafe")) &&
    self.unsafe_const is None {
    self.unsafe_const = Some(name)
  }
  let lps = at(c, "levelParams")
  let t = at(c, "type")
  { name, level_params: self.list(lps, Parser::name), ty: self.expr(t), kind, }
}

///|
fn Parser::inductive_type(
  self : Parser,
  c : Json,
) -> @kernel.ConstantInfo raise ExportError {
  self.constant(
    c,
    Induct({
      num_params: int(at(c, "numParams")),
      num_indices: int(at(c, "numIndices")),
      all: if c is Object(m) && m.get("all") is Some(all) {
        self.list(all, Parser::name)
      } else {
        []
      },
      ctors: self.list(at(c, "ctors"), Parser::name),
      num_nested: int(at(c, "numNested")),
      is_rec: flag(c, "isRec"),
      is_reflexive: flag(c, "isReflexive"),
    }),
  )
}

///|
fn Parser::ctor(
  self : Parser,
  c : Json,
) -> @kernel.ConstantInfo raise ExportError {
  self.constant(
    c,
    Ctor({
      induct: self.name(at(c, "induct")),
      idx: int(at(c, "cidx")),
      num_params: int(at(c, "numParams")),
      num_fields: int(at(c, "numFields")),
    }),
  )
}

///|
fn Parser::recursor(
  self : Parser,
  c : Json,
) -> @kernel.ConstantInfo raise ExportError {
  let induct = if c is Object(m) && m.get("all") is Some([n, ..]) {
    self.name(n)
  } else {
    ""
  }
  self.constant(
    c,
    Rec({
      induct,
      num_params: int(at(c, "numParams")),
      num_indices: int(at(c, "numIndices")),
      num_motives: int(at(c, "numMotives")),
      num_minors: int(at(c, "numMinors")),
      rules: self.list(at(c, "rules"), Parser::rule),
      k: flag(c, "k"),
    }),
  )
}

///|
fn Parser::rule(self : Parser, r : Json) -> @kernel.RecRule raise ExportError {
  {
    ctor: self.name(at(r, "ctor")),
    num_fields: int(at(r, "nfields")),
    rhs: self.expr(at(r, "rhs")),
  }
}
