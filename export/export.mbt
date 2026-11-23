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
/// The name, level and expression tables, indexed by the ids in the file.
priv struct Parser {
  names : Array[String?]
  levels : Array[@kernel.Level?]
  exprs : Array[@kernel.Expr?]
  decls : Array[@kernel.Decl]
  tokens : Tokens // for fast_line
}

///|
/// Parses an export file and returns its declarations in order.
pub fn parse(text : String) -> Array[@kernel.Decl] raise ExportError {
  parse_bytes(@utf8.encode(text))
}

///|
/// Parses an export file given as UTF-8 and returns its declarations in order.
pub fn parse_bytes(data : Bytes) -> Array[@kernel.Decl] raise ExportError {
  let p : Parser = {
    names: [Some("")],
    levels: [Some(Zero)],
    exprs: [],
    decls: [],
    tokens: Tokens::new(),
  }
  let mut start = 0
  let mut line_no = 0
  while start < data.length() {
    let mut end = start
    while end < data.length() && data[end] != b'\n' {
      end += 1
    }
    let s = start
    line_no += 1
    start = end + 1
    if s == end || p.fast_line(data, s, end) {
      continue
    }
    let i = line_no - 1
    let line = @utf8.decode(data[s:end]) catch {
      _ => fail("line \{i + 1}: invalid UTF-8")
    }
    p.parse_line(@json.parse(line, preserve_number_repr=true)) catch {
      ExportError(msg) => fail("line \{i + 1}: \{msg}")
      e => fail("line \{i + 1}: \{e}")
    }
  }
  p.decls
}

///|
/// Each line is an object with an optional id ("in", "il" or "ie") and one
/// key naming its kind, e.g. `{"ie": 5, "app": {"fn": 3, "arg": 4}}`.
fn Parser::parse_line(self : Parser, j : Json) -> Unit raise ExportError {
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
      } else {
        self.decls.push(self.parse_decl(k, v))
      }
  }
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
    (m.get("isUnsafe") is Some(True) || m.get("safety") is Some("unsafe")) {
    fail("\{name}: unsafe declarations are not supported")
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
