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
/// A declaration that MoonLean does not support, such as an unsafe one.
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
  priv exprs : ExprTable
  priv theorems : @hashmap.HashMap[String, Int32] // value ids (drop_proofs)
  priv tokens : Tokens // of the current line
  priv carry : Buffer // an unfinished line from the previous chunk
  priv mut line_no : Int32
  priv on_unsupported : ((Unsupported) -> Unit)?
  priv mut unsafe_const : String? // an unsafe constant on the current line
  priv mut in_decl : Bool // a scratch generation was started for a declaration
}

///|
/// A new parser. An unsupported declaration (an unsafe one, or one of an
/// unknown kind) is an error, unless on_unsupported is given: then it is
/// skipped and passed to on_unsupported, and parsing continues.
///
/// With drop_proofs, the terms of each declaration are built in a scratch
/// generation of the intern table, which ends after on_decl (see `feed`)
/// returns, so on_decl must add the declaration to the environment (or drop
/// it) right away. Only the terms the environment keeps stay in memory: with
/// `env.drop_theorem_values(parser.theorem_value(_))`, not theorem values.
/// The other expressions are kept as compact records, from which they can be
/// built again.
pub fn Parser::new(
  on_unsupported? : (Unsupported) -> Unit,
  drop_proofs~ : Bool = false,
) -> Parser {
  {
    names: [Some("")],
    levels: [Some(Zero)],
    exprs: ExprTable::new(drop_proofs),
    theorems: @hashmap.HashMap([]),
    tokens: Tokens::new(),
    carry: Buffer(),
    line_no: 0,
    on_unsupported,
    unsafe_const: None,
    in_decl: false,
  }
}

///|
/// The value of a theorem read by a parser that drops proofs, built again.
/// Called while a declaration is added, so it is built in its scratch
/// generation and dropped afterwards.
pub fn Parser::theorem_value(self : Parser, name : String) -> @kernel.Expr {
  self.exprs.get(self.theorems[name], self.names)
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
  if s == e {
    return
  }
  let n = self.line_no
  self.unsafe_const = None
  let decl = self.parse_line(d, s, e) catch {
    ExportError(msg) => {
      self.end_decl()
      fail("line \{n}: \{msg}")
    }
  }
  guard decl is Some(d) else { return }
  defer self.end_decl()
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
/// Starts building a declaration's terms (see `Parser::new`).
/// Only a theorem's value is built in a scratch generation: the other terms
/// of a declaration are kept by the environment anyway.
fn Parser::begin_decl(self : Parser) -> Unit {
  if self.exprs.drop_proofs && !self.in_decl {
    self.in_decl = true
    @kernel.begin_scratch()
  }
}

///|
fn Parser::end_decl(self : Parser) -> Unit {
  if self.in_decl {
    self.in_decl = false
    @kernel.end_scratch([])
  }
  if self.exprs.drop_proofs {
    self.exprs.settle()
  }
}

///|
/// Each line is an object with an optional id ("in", "il" or "ie") and one
/// key naming its kind, e.g. `{"ie": 5, "app": {"fn": 3, "arg": 4}}`.
/// Declarations are returned; the other lines define table entries.
fn Parser::parse_line(
  self : Parser,
  d : Bytes,
  s : Int32,
  e : Int32,
) -> @kernel.Decl? raise ExportError {
  let tk = self.tokens
  tk.line(d, s, e)
  if tk.kind[0] != TObj {
    fail("expected an object")
  }
  let mut id = -1
  let mut kind = -1
  for k in tk.items(0) {
    if tk.eq(k, "in") || tk.eq(k, "il") || tk.eq(k, "ie") {
      id = k
    } else {
      kind = k
    }
  }
  if kind < 0 {
    fail("missing line kind")
  }
  let k = tk.text(kind)
  let v = kind + 1
  if id >= 0 {
    let i = tk.int(id + 1)
    match d[tk.start[id] + 1] {
      b'n' => set(self.names, i, Some(self.parse_name(k, v)))
      b'l' => set(self.levels, i, Some(self.parse_level(k, v)))
      _ => self.parse_expr(i, k, v)
    }
  } else if k == "meta" {
    let f = tk.find(v, "format")
    let ver = if f < 0 { -1 } else { tk.find(f, "version") }
    guard ver >= 0 && tk.text(ver).has_prefix("3.") else {
      fail("unsupported export format version")
    }
  } else if decl_kinds.contains(k) {
    return Some(self.parse_decl(k, v))
  } else {
    let name = self.name(tk.field(v, "name")) catch { _ => "?" }
    self.unsupported({
      line: self.line_no,
      name,
      constants: [name],
      reason: "unknown declaration kind \{k}",
    })
  }
  None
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
fn[T] lookup(tbl : Array[T?], i : Int32, what : String) -> T raise ExportError {
  guard i < tbl.length() && tbl[i] is Some(v) else {
    fail("unknown \{what} index \{i}")
  }
  v
}

///|
fn Parser::name(self : Parser, t : Int32) -> String raise ExportError {
  lookup(self.names, self.tokens.int(t), "name")
}

///|
fn Parser::level(self : Parser, t : Int32) -> @kernel.Level raise ExportError {
  lookup(self.levels, self.tokens.int(t), "level")
}

///|
fn Parser::expr(self : Parser, t : Int32) -> @kernel.Expr raise ExportError {
  self.exprs.get(self.expr_id(t), self.names)
}

///|
/// A defined expression id.
fn Parser::expr_id(self : Parser, t : Int32) -> Int32 raise ExportError {
  let i = self.tokens.int(t)
  guard self.exprs.defined(i) else { fail("unknown expression index \{i}") }
  i
}

///|
/// A defined name id.
fn Parser::name_id(self : Parser, t : Int32) -> Int32 raise ExportError {
  self.name(t) |> ignore
  self.tokens.int(t)
}

///|
/// Field k of the object at token o, read by f.
fn[T] Parser::get(
  self : Parser,
  o : Int32,
  k : String,
  f : (Parser, Int32) -> T raise ExportError,
) -> T raise ExportError {
  f(self, self.tokens.field(o, k))
}

///|
fn[T] Parser::list(
  self : Parser,
  t : Int32,
  f : (Parser, Int32) -> T raise ExportError,
) -> Array[T] raise ExportError {
  self.tokens.items(t).map(u => f(self, u))
}

///|
fn Parser::int(self : Parser, t : Int32) -> Int32 raise ExportError {
  self.tokens.int(t)
}

///|
fn Parser::flag(self : Parser, t : Int32) -> Bool raise ExportError {
  self.tokens.flag(t)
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
  v : Int32,
) -> String raise ExportError {
  let pre = self.get(v, "pre", Parser::name)
  match k {
    "str" => join(pre, self.tokens.text(self.tokens.field(v, "str")))
    // Numeric components can exceed 32 bits, so use the number's text.
    "num" => join(pre, self.tokens.text(self.tokens.field(v, "i")))
    _ => fail("unknown name kind \{k}")
  }
}

///|
fn Parser::parse_level(
  self : Parser,
  k : String,
  v : Int32,
) -> @kernel.Level raise ExportError {
  match k {
    "succ" => Succ(self.level(v))
    "max" | "imax" if self.tokens.items(v) is [a, b] => {
      let (a, b) = (self.level(a), self.level(b))
      if k == "max" {
        Max(a, b)
      } else {
        IMax(a, b)
      }
    }
    "param" => Param(self.name(v))
    _ => fail("unknown level kind \{k}")
  }
}

///|
/// Defines expression id i by a line of kind k.
fn Parser::parse_expr(
  self : Parser,
  i : Int32,
  k : String,
  v : Int32,
) -> Unit raise ExportError {
  let t = self.exprs
  let tk = self.tokens
  let leaf = e => t.set_live(i, e)
  match k {
    "bvar" => leaf(@kernel.bvar(tk.int(v)))
    "sort" => leaf(@kernel.sort(self.level(v)))
    "const" =>
      leaf(
        @kernel.cnst(
          self.get(v, "name", Parser::name),
          self.list(tk.field(v, "us"), Parser::level),
        ),
      )
    "app" =>
      t.app(
        i,
        self.get(v, "fn", Parser::expr_id),
        self.get(v, "arg", Parser::expr_id),
      )
    "lam" | "forallE" => {
      let bi = tk.field(v, "binderInfo")
      let bi : @kernel.BinderInfo = if tk.eq(bi, "implicit") {
        Implicit
      } else if tk.eq(bi, "strictImplicit") {
        StrictImplicit
      } else if tk.eq(bi, "instImplicit") {
        InstImplicit
      } else {
        Default
      }
      t.binder(
        i,
        k == "lam",
        self.get(v, "name", Parser::name_id),
        self.get(v, "type", Parser::expr_id),
        self.get(v, "body", Parser::expr_id),
        bi,
        self.names,
      )
    }
    "letE" =>
      t.let_in(
        i,
        self.get(v, "name", Parser::name_id),
        self.get(v, "type", Parser::expr_id),
        self.get(v, "value", Parser::expr_id),
        self.get(v, "body", Parser::expr_id),
        self.names,
      )
    "proj" => {
      let idx = self.get(v, "idx", Parser::int)
      if idx >= 1 << 27 {
        fail("bad projection index \{idx}")
      }
      t.proj(
        i,
        self.get(v, "typeName", Parser::name_id),
        idx,
        self.get(v, "struct", Parser::expr_id),
        self.names,
      )
    }
    "natVal" => {
      let s = tk.text(v)
      if s.is_empty() || !s.iter().all(c => c >= '0' && c <= '9') {
        fail("bad natural number literal \{s}")
      }
      leaf(@kernel.nat(try! @string.parse_bigint(s)))
    }
    "strVal" => leaf(@kernel.str(tk.text(v)))
    // Metadata has no logical meaning; keep only the wrapped expression.
    "mdata" => t.same_as(i, self.get(v, "expr", Parser::expr_id))
    _ => fail("unknown expression kind \{k}")
  }
}

///|
fn Parser::hints(self : Parser, t : Int32) -> @kernel.Hints raise ExportError {
  let tk = self.tokens
  let r = tk.find(t, "regular")
  if tk.eq(t, "opaque") {
    OpaqueHint
  } else if tk.eq(t, "abbrev") {
    Abbrev
  } else if r >= 0 {
    Regular(tk.int(r))
  } else {
    fail("unknown hints \{tk.raw(t)}")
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
  c : Int32,
) -> @kernel.Decl raise ExportError {
  let tk = self.tokens
  match k {
    "axiom" => Single(self.constant(c, Axiom))
    "def" =>
      Single(
        self.constant(
          c,
          Defn(
            self.get(c, "value", Parser::expr),
            self.get(c, "hints", Parser::hints),
          ),
        ),
      )
    "thm" => {
      let value = self.get(c, "value", Parser::expr_id)
      let thm = self.constant(c, Axiom)
      self.begin_decl()
      let thm = { ..thm, kind: Thm(self.exprs.get(value, self.names)), }
      if self.exprs.drop_proofs {
        self.theorems[thm.name] = value
      }
      Single(thm)
    }
    "opaque" =>
      Single(self.constant(c, Opaque(self.get(c, "value", Parser::expr))))
    "quot" => {
      let q = tk.field(c, "kind")
      let kind : @kernel.QuotKind = if tk.eq(q, "type") {
        QuotType
      } else if tk.eq(q, "ctor") {
        QuotMk
      } else if tk.eq(q, "lift") {
        QuotLift
      } else if tk.eq(q, "ind") {
        QuotInd
      } else {
        fail("unknown quotient kind \{tk.raw(q)}")
      }
      Single(self.constant(c, Quot(kind)))
    }
    _ =>
      Inductive(
        self.list(tk.field(c, "types"), Parser::inductive_type),
        self.list(tk.field(c, "ctors"), Parser::ctor),
        self.list(tk.field(c, "recs"), Parser::recursor),
      )
  }
}

///|
/// The fields shared by every constant: name, levelParams and type.
fn Parser::constant(
  self : Parser,
  c : Int32,
  kind : @kernel.ConstKind,
) -> @kernel.ConstantInfo raise ExportError {
  let tk = self.tokens
  let name = self.get(c, "name", Parser::name)
  let unsafe_ = tk.find(c, "isUnsafe")
  let safety = tk.find(c, "safety")
  if (
      (unsafe_ >= 0 && tk.flag(unsafe_)) ||
      (safety >= 0 && tk.eq(safety, "unsafe"))
    ) &&
    self.unsafe_const is None {
    self.unsafe_const = Some(name)
  }
  {
    name,
    level_params: self.list(tk.field(c, "levelParams"), Parser::name),
    ty: self.get(c, "type", Parser::expr),
    kind,
  }
}

///|
fn Parser::inductive_type(
  self : Parser,
  c : Int32,
) -> @kernel.ConstantInfo raise ExportError {
  let all = self.tokens.find(c, "all")
  self.constant(
    c,
    Induct({
      num_params: self.get(c, "numParams", Parser::int),
      num_indices: self.get(c, "numIndices", Parser::int),
      all: if all >= 0 {
        self.list(all, Parser::name)
      } else {
        []
      },
      ctors: self.list(self.tokens.field(c, "ctors"), Parser::name),
      num_nested: self.get(c, "numNested", Parser::int),
      is_rec: self.get(c, "isRec", Parser::flag),
      is_reflexive: self.get(c, "isReflexive", Parser::flag),
    }),
  )
}

///|
fn Parser::ctor(
  self : Parser,
  c : Int32,
) -> @kernel.ConstantInfo raise ExportError {
  self.constant(
    c,
    Ctor({
      induct: self.get(c, "induct", Parser::name),
      idx: self.get(c, "cidx", Parser::int),
      num_params: self.get(c, "numParams", Parser::int),
      num_fields: self.get(c, "numFields", Parser::int),
    }),
  )
}

///|
fn Parser::recursor(
  self : Parser,
  c : Int32,
) -> @kernel.ConstantInfo raise ExportError {
  let all = self.tokens.find(c, "all")
  let induct = if all >= 0 && self.tokens.items(all) is [n, ..] {
    self.name(n)
  } else {
    ""
  }
  self.constant(
    c,
    Rec({
      induct,
      num_params: self.get(c, "numParams", Parser::int),
      num_indices: self.get(c, "numIndices", Parser::int),
      num_motives: self.get(c, "numMotives", Parser::int),
      num_minors: self.get(c, "numMinors", Parser::int),
      rules: self.list(self.tokens.field(c, "rules"), Parser::rule),
      k: self.get(c, "k", Parser::flag),
    }),
  )
}

///|
fn Parser::rule(self : Parser, r : Int32) -> @kernel.RecRule raise ExportError {
  {
    ctor: self.get(r, "ctor", Parser::name),
    num_fields: self.get(r, "nfields", Parser::int),
    rhs: self.get(r, "rhs", Parser::expr),
  }
}
