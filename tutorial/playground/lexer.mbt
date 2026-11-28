// A lexer for the playground's surface syntax: kernel terms written out
// explicitly (every universe level, every argument), plus a few commands.

///|
priv enum Tok {
  Ident(String) // a (dotted) name, or a keyword
  Num(String)
  Str(String)
  Sym(String) // punctuation, `→`, `λ`, ...
  Cmd(String) // `#check`, `#whnf`, ...
  BVarTok(Int32) // `#3`: a raw de Bruijn index
  Eof
}

///|
priv struct Token {
  tok : Tok
  line : Int32
  col : Int32
}

///|
priv suberror SyntaxError {
  SyntaxError(String, Int32, Int32) // message, line, column
}

///|
let keywords : Array[String] = [
  "fun", "let", "in", "Sort", "Prop", "Type", "max", "imax", "proj", "axiom", "def",
  "abbrev", "theorem", "opaque", "inductive", "mutual", "end", "where", "universe",
]

///|
fn is_symbol_char(c : Char) -> Bool {
  "()[]{}⦃⦄:,;|→λ∀Π≡+@=<>≤.#\"-".contains_char(c)
}

///|
fn is_ident_start(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') ||
  (c >= 'A' && c <= 'Z') ||
  c == '_' ||
  c == '«' ||
  (c.to_int() > 127 && !is_symbol_char(c) && c != '«' && c != '»')
}

///|
fn is_ident_rest(c : Char) -> Bool {
  is_ident_start(c) ||
  (c >= '0' && c <= '9') ||
  c == '\'' ||
  c == '!' ||
  c == '?' ||
  c == '✝'
}

///|
fn chars_to_string(cs : Array[Char], a : Int32, b : Int32) -> String {
  String::from_array(cs[a:b])
}

///|
fn lex(src : String) -> Array[Token] raise SyntaxError {
  let cs = src.to_array()
  let n = cs.length()
  let toks : Array[Token] = []
  let mut i = 0
  let mut line = 1
  let mut line_start = 0
  let syms = [
    ":=", "=>", "->", "=?=", ".{", "<=", "(", ")", "{", "}", "[", "]", "⦃", "⦄",
    ":", ",", ";", "|", "→", "λ", "∀", "Π", "≡", "+", "@", "≤",
  ]
  while i < n {
    let c = cs[i]
    if c == '\n' {
      i += 1
      line += 1
      line_start = i
      continue
    }
    if c == ' ' || c == '\t' || c == '\r' {
      i += 1
      continue
    }
    // comments: `-- ...` and `/- ... -/`
    if c == '-' && i + 1 < n && cs[i + 1] == '-' {
      while i < n && cs[i] != '\n' {
        i += 1
      }
      continue
    }
    if c == '/' && i + 1 < n && cs[i + 1] == '-' {
      let mut depth = 0
      while i < n {
        if cs[i] == '/' && i + 1 < n && cs[i + 1] == '-' {
          depth += 1
          i += 2
        } else if cs[i] == '-' && i + 1 < n && cs[i + 1] == '/' {
          depth -= 1
          i += 2
          if depth == 0 {
            break
          }
        } else {
          if cs[i] == '\n' {
            line += 1
            line_start = i + 1
          }
          i += 1
        }
      }
      continue
    }
    let col = i - line_start + 1
    let push = (t : Tok) => toks.push({ tok: t, line, col, })
    if c == '#' {
      let mut j = i + 1
      if j < n && cs[j] >= '0' && cs[j] <= '9' {
        while j < n && cs[j] >= '0' && cs[j] <= '9' {
          j += 1
        }
        push(
          BVarTok(
            @string.parse_int(chars_to_string(cs, i + 1, j)) catch {
              _ => 0
            },
          ),
        )
      } else {
        while j < n && (is_ident_rest(cs[j]) || cs[j] == '_') {
          j += 1
        }
        if j == i + 1 {
          raise SyntaxError("expected a command name after #", line, col)
        }
        push(Cmd(chars_to_string(cs, i, j)))
      }
      i = j
      continue
    }
    if c >= '0' && c <= '9' {
      let mut j = i
      while j < n && cs[j] >= '0' && cs[j] <= '9' {
        j += 1
      }
      push(Num(chars_to_string(cs, i, j)))
      i = j
      continue
    }
    if c == '"' {
      let buf = StringBuilder()
      let mut j = i + 1
      while j < n && cs[j] != '"' {
        if cs[j] == '\\' && j + 1 < n {
          j += 1
          match cs[j] {
            'n' => buf.write_char('\n')
            't' => buf.write_char('\t')
            ch => buf.write_char(ch)
          }
        } else {
          if cs[j] == '\n' {
            raise SyntaxError("unterminated string literal", line, col)
          }
          buf.write_char(cs[j])
        }
        j += 1
      }
      if j >= n {
        raise SyntaxError("unterminated string literal", line, col)
      }
      push(Str(buf.to_string()))
      i = j + 1
      continue
    }
    if is_ident_start(c) {
      // A dotted name: components separated by `.`, each an identifier or «quoted».
      let buf = StringBuilder()
      let mut j = i
      while true {
        if j < n && cs[j] == '«' {
          let mut k = j + 1
          while k < n && cs[k] != '»' {
            k += 1
          }
          if k >= n {
            raise SyntaxError("unterminated «name»", line, col)
          }
          buf.write_string(chars_to_string(cs, j + 1, k))
          j = k + 1
        } else {
          let s = j
          while j < n && is_ident_rest(cs[j]) {
            j += 1
          }
          if j == s {
            break
          }
          buf.write_string(chars_to_string(cs, s, j))
        }
        // continue with `.component` (but not `.{`, which starts levels)
        if j + 1 < n &&
          cs[j] == '.' &&
          (is_ident_start(cs[j + 1]) || (cs[j + 1] >= '0' && cs[j + 1] <= '9')) {
          buf.write_char('.')
          j += 1
        } else {
          break
        }
      }
      push(Ident(buf.to_string()))
      i = j
      continue
    }
    let mut matched = false
    for s in syms {
      let sc = s.to_array()
      if i + sc.length() <= n && chars_to_string(cs, i, i + sc.length()) == s {
        push(
          Sym(if s == "->" { "→" } else if s == "=?=" { "≡" } else { s }),
        )
        i += sc.length()
        matched = true
        break
      }
    }
    if !matched {
      raise SyntaxError("unexpected character '\{c}'", line, col)
    }
  }
  toks.push({ tok: Eof, line, col: i - line_start + 1, })
  toks
}
