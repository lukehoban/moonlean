// Printing kernel terms in the playground's surface syntax (so that printed
// terms can be pasted back), and as a tree for the expression explorer.

///|
/// A binder name as shown: hygienic names (`a._@.Mod._hyg.3`) as `a✝`.
fn display_name(n : String) -> String {
  match n.find("._@") {
    Some(i) => n.clamped_view(start=0, end=i).to_owned() + "✝"
    None => if n == "" || n == "[anonymous]" { "x" } else { n }
  }
}

///|
fn print_level(l : @kernel.Level) -> String {
  match l {
    Zero => "0"
    Succ(_) => {
      let mut n = 0
      let mut b = l
      while b is Succ(inner) {
        n += 1
        b = inner
      }
      if b is Zero {
        "\{n}"
      } else {
        "\{level_atom(b)}+\{n}"
      }
    }
    Max(a, b) => "max \{level_atom(a)} \{level_atom(b)}"
    IMax(a, b) => "imax \{level_atom(a)} \{level_atom(b)}"
    Param(u) => u
  }
}

///|
fn level_atom(l : @kernel.Level) -> String {
  match l {
    Zero | Param(_) => print_level(l)
    Succ(_) if succ_base(l) is Zero => print_level(l)
    _ => "(\{print_level(l)})"
  }
}

///|
fn succ_base(l : @kernel.Level) -> @kernel.Level {
  match l {
    Succ(b) => succ_base(b)
    _ => l
  }
}

///|
/// Whether bound variable k (relative to e) occurs in e.
fn has_loose(e : @kernel.Expr, k : Int32) -> Bool {
  if e.bvar_range <= k {
    return false
  }
  match e.node {
    BVar(i) => i == k
    App(f, a) => has_loose(f, k) || has_loose(a, k)
    Lam(ty~, body~, ..) | Pi(ty~, body~, ..) =>
      has_loose(ty, k) || has_loose(body, k + 1)
    Let(_, t, v, b) => has_loose(t, k) || has_loose(v, k) || has_loose(b, k + 1)
    Proj(_, _, x) => has_loose(x, k)
    _ => false
  }
}

///|
fn app_args(e : @kernel.Expr) -> (@kernel.Expr, Array[@kernel.Expr]) {
  let args = []
  let mut f = e
  while f.node is App(g, a) {
    args.push(a)
    f = g
  }
  args.rev_in_place()
  (f, args)
}

///|
fn mk_apps(f : @kernel.Expr, args : ArrayView[@kernel.Expr]) -> @kernel.Expr {
  let mut r = f
  for a in args {
    r = @kernel.app(r, a)
  }
  r
}

///|
fn brackets(info : @kernel.BinderInfo) -> (String, String) {
  match info {
    Default => ("(", ")")
    Implicit => ("{", "}")
    StrictImplicit => ("⦃", "⦄")
    InstImplicit => ("[", "]")
  }
}

///|
priv struct Printer {
  buf : StringBuilder
  names : Array[String]
  limit : Int32
  raw : Bool // print bound variables as #i
  mut len : Int32
  mut depth : Int32
}

///|
/// Prints e, cut off with `…` after about limit characters. With raw, bound
/// variables are printed as de Bruijn indices `#i`.
fn print_expr(
  e : @kernel.Expr,
  limit~ : Int32 = 4000,
  raw~ : Bool = false,
) -> String {
  let p = { buf: StringBuilder(), names: [], limit, raw, len: 0, depth: 0, }
  p.pr(e, 0)
  if p.len > limit {
    p.buf.write_string("…")
  }
  p.buf.to_string()
}

///|
fn Printer::write(self : Printer, s : String) -> Unit {
  if self.len <= self.limit {
    self.buf.write_string(s)
    self.len += s.length()
  }
}

///|
fn Printer::fresh(self : Printer, n : String) -> String {
  let base = display_name(n)
  if !self.names.contains(base) {
    return base
  }
  let mut i = 1
  while self.names.contains("\{base}_\{i}") {
    i += 1
  }
  "\{base}_\{i}"
}

///|
/// prec: 0 anything; 1 no binders or arrows (arrow domain); 2 no
/// applications either (function arguments).
fn Printer::pr(self : Printer, e : @kernel.Expr, prec : Int32) -> Unit {
  if self.len > self.limit {
    return
  }
  if self.depth > 300 {
    self.write("…")
    return
  }
  self.depth += 1
  defer {
    self.depth -= 1
  }
  let paren = (need : Bool, f : () -> Unit) => {
    if need {
      self.write("(")
    }
    f()
    if need {
      self.write(")")
    }
  }
  match e.node {
    BVar(i) =>
      if !self.raw && i < self.names.length() {
        self.write(self.names[self.names.length() - 1 - i])
      } else {
        self.write("#\{i}")
      }
    FVar(n, _, _) => self.write(display_name(n))
    Sort(Zero) => self.write("Prop")
    Sort(Succ(Zero)) => self.write("Type")
    Sort(Succ(l)) => paren(prec >= 2, () => self.write("Type \{level_atom(l)}"))
    Sort(l) => paren(prec >= 2, () => self.write("Sort \{level_atom(l)}"))
    Const(n, []) => self.write(n)
    Const(n, ls) => self.write("\{n}.{\{ls.map(print_level).join(", ")}}")
    NatLit(v) => self.write(v.to_string())
    StrLit(s) => self.write(s.escape())
    App(_, _) => {
      let (f, args) = app_args(e)
      paren(prec >= 2, () => {
        self.pr(f, 2)
        for a in args {
          self.write(" ")
          self.pr(a, 2)
        }
      })
    }
    Proj(s, i, x) =>
      paren(prec >= 2, () => {
        self.write("proj \{s} \{i} ")
        self.pr(x, 2)
      })
    Lam(..) =>
      paren(prec >= 1, () => {
        self.write("fun")
        let mut b = e
        let mut n = 0
        while b.node is Lam(name~, ty~, body~, info~) {
          let (o, c) = brackets(info)
          let shown = self.fresh(name)
          self.write(" \{o}\{shown} : ")
          self.pr(ty, 0)
          self.write(c)
          self.names.push(shown)
          n += 1
          b = body
        }
        self.write(" => ")
        self.pr(b, 0)
        for _ in 0..<n {
          self.names.pop() |> ignore
        }
      })
    Pi(name~, ty~, body~, info~) =>
      paren(prec >= 1, () => {
        let shown = self.fresh(name)
        if has_loose(body, 0) || info is (Implicit | StrictImplicit) {
          let (o, c) = brackets(info)
          self.write("\{o}\{shown} : ")
          self.pr(ty, 0)
          self.write("\{c} → ")
        } else if info is InstImplicit {
          self.write("[")
          self.pr(ty, 0)
          self.write("] → ")
        } else {
          self.pr(ty, 1)
          self.write(" → ")
        }
        self.names.push(shown)
        self.pr(body, 0)
        self.names.pop() |> ignore
      })
    Let(n, t, v, b) =>
      paren(prec >= 1, () => {
        let shown = self.fresh(n)
        self.write("let \{shown} : ")
        self.pr(t, 0)
        self.write(" := ")
        self.pr(v, 0)
        self.write("; ")
        self.names.push(shown)
        self.pr(b, 0)
        self.names.pop() |> ignore
      })
  }
}

///|
/// The term as a tree for the explorer: each node has a kind `k`, a label
/// `t`, children `c`; binders have an `id` that their bound variables `ref`.
fn expr_tree(e : @kernel.Expr) -> Json {
  let scope : Array[(Int32, String)] = []
  let mut next = 0
  let mut count = 0
  fn go(e : @kernel.Expr) -> Json {
    count += 1
    if count > 400 {
      return { "k": "more", "t": "…", "c": [] }
    }
    match e.node {
      BVar(i) =>
        if i < scope.length() {
          let (id, n) = scope[scope.length() - 1 - i]
          { "k": "bvar", "t": "#\{i}", "name": n, "ref": id, "c": [] }
        } else {
          { "k": "bvar", "t": "#\{i}", "c": [] }
        }
      FVar(n, _, _) => { "k": "fvar", "t": n, "c": [] }
      Sort(l) => { "k": "sort", "t": "Sort \{level_atom(l)}", "c": [] }
      Const(n, []) => { "k": "const", "t": n, "c": [] }
      Const(n, ls) =>
        {
          "k": "const",
          "t": "\{n}.{\{ls.map(print_level).join(", ")}}",
          "c": [],
        }
      NatLit(v) => { "k": "lit", "t": v.to_string(), "c": [] }
      StrLit(s) => { "k": "lit", "t": s.escape(), "c": [] }
      App(f, a) => {
        let fj = go(f)
        let aj = go(a)
        { "k": "app", "t": "app", "c": [fj, aj] }
      }
      Proj(s, i, x) => {
        let xj = go(x)
        { "k": "proj", "t": "proj \{s} \{i}", "c": [xj] }
      }
      Lam(name~, ty~, body~, info~) | Pi(name~, ty~, body~, info~) => {
        let k = if e.node is Lam(..) { "lam" } else { "forallE" }
        let tj = go(ty)
        let id = next
        next += 1
        let n = display_name(name)
        scope.push((id, n))
        let bj = go(body)
        scope.pop() |> ignore
        let (o, c) = brackets(info)
        { "k": k, "t": "\{k} \{o}\{n}\{c}", "id": id, "name": n, "c": [tj, bj] }
      }
      Let(n, t, v, b) => {
        let tj = go(t)
        let vj = go(v)
        let id = next
        next += 1
        let n = display_name(n)
        scope.push((id, n))
        let bj = go(b)
        scope.pop() |> ignore
        {
          "k": "letE",
          "t": "letE \{n}",
          "id": id,
          "name": n,
          "c": [tj, vj, bj],
        }
      }
    }
  }

  go(e)
}
