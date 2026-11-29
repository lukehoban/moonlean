// A JSON tokenizer for export lines. A line is tokenized into flat, reused
// buffers instead of a tree of Json values, so that nothing is allocated per
// line; values are then read by token index.

///|
const TNum = 0

///|
const TStr = 1

///|
const TLit = 2 // true, false or null

///|
const TArr = 3

///|
const TObj = 4

///|
const TEnd = 5 // the end of an array or object

///|
/// The tokens of the current line: kind, byte range and value: for a number,
/// its value if it is a non-negative Int32 (-1 otherwise); for a string, 1 if
/// it has escapes; for a literal, 1 if it is true.
priv struct Tokens {
  mut d : Bytes // the line
  kind : Array[Int32]
  start : Array[Int32]
  end : Array[Int32]
  val : Array[Int32]
}

///|
fn Tokens::new() -> Tokens {
  { d: b"", kind: [], start: [], end: [], val: [], }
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
fn skip_ws(d : Bytes, i : Int32, e : Int32) -> Int32 {
  let mut i = i
  while i < e && d[i] is (b' ' | b'\t' | b'\r') {
    i += 1
  }
  i
}

///|
/// Tokenizes the line d[s:e], which must be one JSON value.
fn Tokens::line(
  self : Tokens,
  d : Bytes,
  s : Int32,
  e : Int32,
) -> Unit raise ExportError {
  self.d = d
  self.kind.clear()
  self.start.clear()
  self.end.clear()
  self.val.clear()
  let j = self.value(s, e)
  if j < 0 || skip_ws(d, j, e) != e {
    fail("invalid JSON")
  }
}

///|
/// Tokenizes the JSON value at d[i:e], returning the position after it, or -1
/// if it is not valid.
fn Tokens::value(self : Tokens, i : Int32, e : Int32) -> Int32 {
  let d = self.d
  let i = skip_ws(d, i, e)
  if i >= e {
    return -1
  }
  match d[i] {
    b'"' => {
      let mut j = i + 1
      let mut esc = 0
      while j < e {
        let c = d[j]
        if c == b'"' {
          self.push(TStr, i + 1, j, esc)
          return j + 1
        }
        if c < b' ' {
          return -1
        }
        if c == b'\\' {
          esc = 1
          j += 1
        }
        j += 1
      }
      -1
    }
    b'-' | b'0'..<=b'9' => {
      let mut j = i
      while j < e && d[j] is (b'0'..<=b'9' | b'-' | b'+' | b'.' | b'e' | b'E') {
        j += 1
      }
      let mut v = 0L
      for k in i..<j {
        if d[k] is (b'0'..<=b'9') && v <= 2147483647L {
          v = v * 10L + (d[k].to_int64() - 48L)
        } else {
          v = -1L
          break
        }
      }
      self.push(TNum, i, j, if v <= 2147483647L { v.to_int() } else { -1 })
      j
    }
    b't' | b'f' | b'n' => {
      let w = match d[i] {
        b't' => "true"
        b'f' => "false"
        _ => "null"
      }
      for k in 0..<w.length() {
        if i + k >= e || d[i + k].to_int() != w.at(k).to_int() {
          return -1
        }
      }
      self.push(TLit, i, i + w.length(), if d[i] == b't' { 1 } else { 0 })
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
          j = self.value(j, e)
          if j < 0 || self.kind[k] != TStr {
            return -1
          }
          j = skip_ws(d, j, e)
          if j >= e || d[j] != b':' {
            return -1
          }
          j += 1
        }
        j = self.value(j, e)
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
  let mut depth = 0
  let mut t = t
  while true {
    match self.kind[t] {
      TArr | TObj => depth += 1
      TEnd => depth -= 1
      _ => ()
    }
    t += 1
    if depth == 0 {
      return t
    }
  }
  t
}

///|
/// The tokens of the elements of the array at token t (for an object, of its
/// keys; the value of key k is k + 1).
fn Tokens::items(self : Tokens, t : Int32) -> Array[Int32] raise ExportError {
  let obj = self.kind[t] == TObj
  if !obj && self.kind[t] != TArr {
    fail("expected an array")
  }
  let r = []
  let mut u = t + 1
  while self.kind[u] != TEnd {
    r.push(u)
    u = self.skip(if obj { u + 1 } else { u })
  }
  r
}

///|
/// Whether token t is the string k (k has no escapes).
fn Tokens::eq(self : Tokens, t : Int32, k : String) -> Bool {
  let d = self.d
  let s = self.start[t]
  if self.kind[t] != TStr || self.end[t] - s != k.length() {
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
/// The value token of field k of the object at token o (the last one, if k
/// is repeated), or -1.
fn Tokens::find(self : Tokens, o : Int32, k : String) -> Int32 {
  if self.kind[o] != TObj {
    return -1
  }
  let mut r = -1
  let mut t = o + 1
  while self.kind[t] != TEnd {
    if self.eq(t, k) {
      r = t + 1
    }
    t = self.skip(t + 1)
  }
  r
}

///|
/// The value token of field k of the object at token o.
fn Tokens::field(
  self : Tokens,
  o : Int32,
  k : String,
) -> Int32 raise ExportError {
  let t = self.find(o, k)
  if t < 0 {
    fail("missing field \{k}")
  }
  t
}

///|
/// The non-negative integer at token t.
fn Tokens::int(self : Tokens, t : Int32) -> Int32 raise ExportError {
  if self.kind[t] != TNum || self.val[t] < 0 {
    fail("expected an integer, got \{self.raw(t)}")
  }
  self.val[t]
}

///|
/// Whether token t is true.
fn Tokens::flag(self : Tokens, t : Int32) -> Bool raise ExportError {
  if self.kind[t] != TLit {
    fail("expected a boolean, got \{self.raw(t)}")
  }
  self.val[t] == 1
}

///|
/// The JSON text of the value at token t (for error messages).
fn Tokens::raw(self : Tokens, t : Int32) -> String {
  let d = self.d
  let e = self.end[self.skip(t) - 1]
  let s = self.start[t] - (if self.kind[t] == TStr { 1 } else { 0 })
  let e = e + (if self.kind[t] is (TStr | TArr | TObj) { 1 } else { 0 })
  @utf8.decode_lossy(d[s:e])
}

///|
/// The text of number or string token t (decoded).
fn Tokens::text(self : Tokens, t : Int32) -> String raise ExportError {
  let d = self.d
  if self.kind[t] != TStr && self.kind[t] != TNum {
    fail("expected a string, got \{self.raw(t)}")
  }
  let s = self.start[t]
  let e = self.end[t]
  if self.val[t] == 1 && self.kind[t] == TStr {
    return unescape(d, s, e)
  }
  let mut ascii = true
  for i in s..<e {
    if d[i] >= b'\x80' {
      ascii = false
      break
    }
  }
  if !ascii {
    return @utf8.decode(d[s:e]) catch { _ => fail("invalid UTF-8") }
  }
  let b = StringBuilder(capacity=e - s)
  for i in s..<e {
    b.write_char(d[i].to_int().unsafe_to_char())
  }
  b.to_string()
}

///|
fn hex4(d : Bytes, i : Int32, e : Int32) -> Int32 raise ExportError {
  if i + 4 > e {
    fail("bad string escape")
  }
  let mut v = 0
  for k in i..<(i + 4) {
    v = v * 16 +
      (match d[k] {
        b'0'..<=b'9' as c => c.to_int() - '0'
        b'a'..<=b'f' as c => c.to_int() - 'a' + 10
        b'A'..<=b'F' as c => c.to_int() - 'A' + 10
        _ => fail("bad string escape")
      })
  }
  v
}

///|
/// The JSON string d[s:e] (without its quotes), with its escapes decoded.
fn unescape(d : Bytes, s : Int32, e : Int32) -> String raise ExportError {
  let b = StringBuilder()
  let mut run = s
  let mut i = s
  while i < e {
    if d[i] != b'\\' {
      i += 1
      continue
    }
    b.write_string(@utf8.decode(d[run:i]) catch { _ => fail("invalid UTF-8") })
    let c = d[i + 1]
    i += 2
    match c {
      b'"' => b.write_char('"')
      b'\\' => b.write_char('\\')
      b'/' => b.write_char('/')
      b'b' => b.write_char('\b')
      b'f' => b.write_char('\u{0c}')
      b'n' => b.write_char('\n')
      b'r' => b.write_char('\r')
      b't' => b.write_char('\t')
      b'u' => {
        let mut v = hex4(d, i, e)
        i += 4
        if v >= 0xD800 && v < 0xDC00 {
          guard i + 1 < e && d[i] == b'\\' && d[i + 1] == b'u' else {
            fail("bad string escape")
          }
          let w = hex4(d, i + 2, e)
          guard w >= 0xDC00 && w < 0xE000 else { fail("bad string escape") }
          v = 0x10000 + ((v - 0xD800) << 10) + (w - 0xDC00)
          i += 6
        } else if v >= 0xDC00 && v < 0xE000 {
          fail("bad string escape")
        }
        b.write_char(v.unsafe_to_char())
      }
      _ => fail("bad string escape")
    }
    run = i
  }
  b.write_string(@utf8.decode(d[run:e]) catch { _ => fail("invalid UTF-8") })
  b.to_string()
}
