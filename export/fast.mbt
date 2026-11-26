// A fast path for the lines that make up nearly all of an export (names,
// levels and expressions). The line is tokenized into flat, reused buffers
// instead of a Json value, so nothing is allocated per line. Only a subset of
// JSON is understood (non-negative integers, strings without escapes,
// booleans, arrays and objects); for anything else, or anything the fast path
// cannot resolve, it declines and the line goes through @json.parse, so
// results and error messages are those of the general path.

///|
const TNum = 0

///|
const TStr = 1

///|
const TFlag = 2

///|
const TArr = 3

///|
const TObj = 4

///|
const TEnd = 5

///|
/// The tokens of the current line: kind, byte range and, for numbers of at
/// most 9 digits, the value (-1 otherwise).
priv struct Tokens {
  kind : Array[Int32]
  start : Array[Int32]
  end : Array[Int32]
  val : Array[Int32]
}

///|
fn Tokens::new() -> Tokens {
  { kind: [], start: [], end: [], val: [], }
}

///|
fn Tokens::push(
  self : Tokens,
  k : Int32,
  s : Int32,
  e : Int32,
  v : Int32,
) -> Unit {
  self.kind.push(k)
  self.start.push(s)
  self.end.push(e)
  self.val.push(v)
}

///|
fn Tokens::clear(self : Tokens) -> Unit {
  self.kind.clear()
  self.start.clear()
  self.end.clear()
  self.val.clear()
}

///|
fn skip_ws(d : Bytes, i : Int32, e : Int32) -> Int32 {
  let mut i = i
  while i < e && d[i] is (b' ' | b'\t' | b'\r') {
    i += 1
  }
  i
}

///|
/// Tokenizes the JSON value at d[i:e], returning the position after it, or -1
/// if it is not in the supported subset.
fn Tokens::value(self : Tokens, d : Bytes, i : Int32, e : Int32) -> Int32 {
  let i = skip_ws(d, i, e)
  if i >= e {
    return -1
  }
  match d[i] {
    b'"' => {
      let mut j = i + 1
      while j < e {
        let c = d[j]
        if c == b'"' {
          self.push(TStr, i + 1, j, -1)
          return j + 1
        }
        if c == b'\\' || c < b' ' {
          return -1
        }
        j += 1
      }
      -1
    }
    b'0'..<=b'9' => {
      let mut j = i
      let mut v = 0
      while j < e && d[j] is (b'0'..<=b'9') {
        v = v * 10 + (d[j].to_int() - '0')
        j += 1
      }
      if (j < e && d[j] is (b'.' | b'e' | b'E')) || (j - i > 1 && d[i] == b'0') {
        return -1
      }
      self.push(TNum, i, j, if j - i <= 9 { v } else { -1 })
      j
    }
    b't' | b'f' => {
      let w = if d[i] == b't' { "true" } else { "false" }
      for k in 0..<w.length() {
        if i + k >= e || d[i + k].to_int() != w.at(k).to_int() {
          return -1
        }
      }
      self.push(TFlag, i, i + w.length(), -1)
      i + w.length()
    }
    b'[' | b'{' => {
      let obj = d[i] == b'{'
      let close = if obj { b'}' } else { b']' }
      self.push(if obj { TObj } else { TArr }, i, i, -1)
      let mut j = skip_ws(d, i + 1, e)
      if j < e && d[j] == close {
        self.push(TEnd, j, j, -1)
        return j + 1
      }
      while true {
        if obj {
          let k = self.kind.length()
          j = self.value(d, j, e)
          if j < 0 || self.kind[k] != TStr {
            return -1
          }
          j = skip_ws(d, j, e)
          if j >= e || d[j] != b':' {
            return -1
          }
          j += 1
        }
        j = self.value(d, j, e)
        if j < 0 {
          return -1
        }
        j = skip_ws(d, j, e)
        if j < e && d[j] == close {
          self.push(TEnd, j, j, -1)
          return j + 1
        }
        if j >= e || d[j] != b',' {
          return -1
        }
        j += 1
      }
      -1
    }
    _ => -1
  }
}

///|
/// The token after the value starting at token t.
fn Tokens::skip(self : Tokens, t : Int32) -> Int32 {
  if self.kind[t] is (TArr | TObj) {
    let mut depth = 0
    let mut t = t
    while true {
      match self.kind[t] {
        TArr | TObj => depth += 1
        TEnd => {
          depth -= 1
          if depth == 0 {
            return t + 1
          }
        }
        _ => ()
      }
      t += 1
    }
  }
  t + 1
}

///|
/// Whether string token t is exactly k (an ASCII string).
fn Tokens::key_is(self : Tokens, d : Bytes, t : Int32, k : String) -> Bool {
  let s = self.start[t]
  if self.end[t] - s != k.length() {
    return false
  }
  for i in 0..<k.length() {
    if d[s + i].to_int() != k.at(i).to_int() {
      return false
    }
  }
  true
}

///|
/// The value token of field k of the object at token o (the last one, as with
/// a Json map), or -1.
fn Tokens::field(self : Tokens, d : Bytes, o : Int32, k : String) -> Int32 {
  if self.kind[o] != TObj {
    return -1
  }
  let mut r = -1
  let mut t = o + 1
  while self.kind[t] != TEnd {
    if self.key_is(d, t, k) {
      r = t + 1
    }
    t = self.skip(t + 1)
  }
  r
}

///|
/// The (small, non-negative) number at token t, or -1.
fn Tokens::num(self : Tokens, t : Int32) -> Int32 {
  if t >= 0 && self.kind[t] == TNum {
    self.val[t]
  } else {
    -1
  }
}

///|
fn[T] entry(tbl : Array[T?], i : Int32) -> T? {
  if i < 0 || i >= tbl.length() {
    None
  } else {
    tbl[i]
  }
}

///|
fn Parser::text(self : Parser, d : Bytes, t : Int32, kind : Int32) -> String? {
  if t < 0 || self.tokens.kind[t] != kind {
    return None
  }
  let s = self.tokens.start[t]
  let e = self.tokens.end[t]
  let mut ascii = true
  for i in s..<e {
    if d[i] >= b'\x80' {
      ascii = false
      break
    }
  }
  if ascii {
    let b = StringBuilder(capacity=e - s)
    for i in s..<e {
      b.write_char(d[i].to_int().unsafe_to_char())
    }
    Some(b.to_string())
  } else {
    try @utf8.decode(d[s:e]) catch {
      _ => None
    } noraise {
      s => Some(s)
    }
  }
}

///|
/// Parses a name, level or expression line d[s:e], returning false if the
/// line has to go through the general path.
fn Parser::fast_line(self : Parser, d : Bytes, s : Int32, e : Int32) -> Bool {
  let tk = self.tokens
  tk.clear()
  let j = tk.value(d, s, e)
  if j < 0 || skip_ws(d, j, e) != e || tk.kind[0] != TObj {
    return false
  }
  // Exactly two fields: an id and the kind of line.
  let k1 = 1
  if tk.kind[k1] == TEnd {
    return false
  }
  let k2 = tk.skip(k1 + 1)
  if tk.kind[k2] == TEnd || tk.kind[tk.skip(k2 + 1)] != TEnd {
    return false
  }
  let is_id = t => {
    tk.key_is(d, t, "in") || tk.key_is(d, t, "il") || tk.key_is(d, t, "ie")
  }
  let (id, kind) = if is_id(k1) { (k1, k2) } else { (k2, k1) }
  let i = tk.num(id + 1)
  if !is_id(id) || is_id(kind) || i < 0 {
    return false
  }
  let v = kind + 1
  let name = t => entry(self.names, tk.num(t))
  let level = t => entry(self.levels, tk.num(t))
  let kind_is = k => tk.key_is(d, kind, k)
  match d[tk.start[id] + 1] {
    b'n' => {
      guard name(tk.field(d, v, "pre")) is Some(pre) else { return false }
      let part = if kind_is("str") {
        self.text(d, tk.field(d, v, "str"), TStr)
      } else if kind_is("num") {
        // Numeric components can exceed 32 bits, so use the number's text.
        self.text(d, tk.field(d, v, "i"), TNum)
      } else {
        None
      }
      guard part is Some(part) else { return false }
      set(self.names, i, Some(join(pre, part)))
    }
    b'l' => {
      let l : @kernel.Level? = if kind_is("succ") {
        level(v).map(l => Succ(l))
      } else if kind_is("param") {
        name(v).map(n => Param(n))
      } else if (kind_is("max") || kind_is("imax")) &&
        tk.kind[v] == TArr &&
        v + 3 < tk.kind.length() &&
        tk.kind[v + 3] == TEnd {
        match (level(v + 1), level(v + 2)) {
          (Some(a), Some(b)) =>
            Some(if kind_is("max") { Max(a, b) } else { IMax(a, b) })
          _ => None
        }
      } else {
        None
      }
      guard l is Some(l) else { return false }
      set(self.levels, i, Some(l))
    }
    _ => {
      guard self.fast_expr(d, i, kind, v) else { return false }
    }
  }
  true
}

///|
/// Defines expression id i, returning false if the line has to go through
/// the general path.
fn Parser::fast_expr(
  self : Parser,
  d : Bytes,
  i : Int32,
  kind : Int32,
  v : Int32,
) -> Bool {
  let tk = self.tokens
  let t = self.exprs
  let name_id = k => {
    let n = tk.num(tk.field(d, v, k))
    if entry(self.names, n) is Some(_) {
      n
    } else {
      -1
    }
  }
  let expr = k => {
    let e = tk.num(tk.field(d, v, k))
    if t.defined(e) {
      e
    } else {
      -1
    }
  }
  let kind_is = k => tk.key_is(d, kind, k)
  let leaf = (e : @kernel.Expr?) => {
    guard e is Some(e) else { return false }
    t.set_live(i, e)
    true
  }
  if kind_is("app") {
    let f = expr("fn")
    let a = expr("arg")
    guard f >= 0 && a >= 0 else { return false }
    t.app(i, f, a)
  } else if kind_is("lam") || kind_is("forallE") {
    let n = name_id("name")
    let ty = expr("type")
    let b = expr("body")
    guard n >= 0 && ty >= 0 && b >= 0 else { return false }
    let bi = tk.field(d, v, "binderInfo")
    if bi < 0 {
      return false
    }
    let bi : @kernel.BinderInfo = if tk.kind[bi] != TStr {
      Default
    } else if tk.key_is(d, bi, "implicit") {
      Implicit
    } else if tk.key_is(d, bi, "strictImplicit") {
      StrictImplicit
    } else if tk.key_is(d, bi, "instImplicit") {
      InstImplicit
    } else {
      Default
    }
    t.binder(i, kind_is("lam"), n, ty, b, bi, self.names)
  } else if kind_is("const") {
    let us = tk.field(d, v, "us")
    guard entry(self.names, tk.num(tk.field(d, v, "name"))) is Some(n) &&
      us >= 0 &&
      tk.kind[us] == TArr else {
      return false
    }
    let ls = []
    let mut u = us + 1
    while tk.kind[u] != TEnd {
      guard entry(self.levels, tk.num(u)) is Some(l) else { return false }
      ls.push(l)
      u = tk.skip(u)
    }
    return leaf(Some(@kernel.cnst(n, ls)))
  } else if kind_is("letE") {
    let n = name_id("name")
    let ty = expr("type")
    let x = expr("value")
    let b = expr("body")
    guard n >= 0 && ty >= 0 && x >= 0 && b >= 0 else { return false }
    t.let_in(i, n, ty, x, b, self.names)
  } else if kind_is("proj") {
    let idx = tk.num(tk.field(d, v, "idx"))
    let n = name_id("typeName")
    let s = expr("struct")
    guard n >= 0 && idx >= 0 && idx < 1 << 27 && s >= 0 else { return false }
    t.proj(i, n, idx, s, self.names)
  } else if kind_is("bvar") {
    let b = tk.num(v)
    return leaf(if b < 0 { None } else { Some(@kernel.bvar(b)) })
  } else if kind_is("sort") {
    return leaf(entry(self.levels, tk.num(v)).map(@kernel.sort))
  } else if kind_is("strVal") {
    return leaf(self.text(d, v, TStr).map(@kernel.str))
  } else {
    return false
  }
  true
}
