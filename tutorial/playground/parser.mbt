// The parser: tokens to kernel terms and commands. Names are resolved while
// parsing (binders become de Bruijn indices, other names constants), so each
// command is parsed against the environment left by the commands before it.

///|
priv enum Command {
  Universe(Array[String])
  Decl(String, String, Array[String], @kernel.Expr, @kernel.Expr?) // kind, name, level params, type, value
  Inductive(
    Array[String],
    Int32,
    Array[(String, @kernel.Expr)],
    Array[Array[(String, @kernel.Expr)]],
  )
  Check(@kernel.Expr)
  Whnf(@kernel.Expr)
  WhnfCore(@kernel.Expr)
  Steps(@kernel.Expr)
  Defeq(@kernel.Expr, @kernel.Expr)
  Print(String)
  PrintAxioms(String)
  Tree(@kernel.Expr)
  Guard(@kernel.Expr, @kernel.Expr)
  GuardDefeq(@kernel.Expr, @kernel.Expr, Bool)
  GuardAlpha(@kernel.Expr, @kernel.Expr)
  GuardProp(@kernel.Expr, Bool)
  LevelCmp(@kernel.Level, String, @kernel.Level)
  Fails(Command)
}

///|
priv struct Binder {
  name : String
  ty : @kernel.Expr
  info : @kernel.BinderInfo
}

///|
priv struct Parser {
  toks : Array[Token]
  mut pos : Int32
  env : @kernel.Env
  scope : Array[String] // binder names, innermost last
  universes : Array[String] // declared with `universe`
  mut allowed : Array[String]? // a declaration's explicit universe parameters
  used : Array[String] // universe parameters used by the current declaration
  pending : Array[String] // inductive types being declared
  mut pending_levels : Array[String]
}

///|
fn Parser::new(src : String, env : @kernel.Env) -> Parser raise SyntaxError {
  {
    toks: lex(src),
    pos: 0,
    env,
    scope: [],
    universes: [],
    allowed: None,
    used: [],
    pending: [],
    pending_levels: [],
  }
}

///|
fn Parser::peek(self : Parser) -> Tok {
  self.toks[self.pos].tok
}

///|
fn Parser::peek_at(self : Parser, k : Int32) -> Tok {
  let i = self.pos + k
  if i < self.toks.length() {
    self.toks[i].tok
  } else {
    Eof
  }
}

///|
fn Parser::error(self : Parser, msg : String) -> SyntaxError {
  let t = self.toks[self.pos]
  SyntaxError(msg, t.line, t.col)
}

///|
fn tok_text(t : Tok) -> String {
  match t {
    Ident(s) | Num(s) | Sym(s) | Cmd(s) => "'\{s}'"
    Str(s) => s.escape()
    BVarTok(i) => "'#\{i}'"
    Eof => "end of input"
  }
}

///|
fn Parser::is_sym(self : Parser, s : String) -> Bool {
  self.peek() is Sym(x) && x == s
}

///|
fn Parser::is_kw(self : Parser, s : String) -> Bool {
  self.peek() is Ident(x) && x == s
}

///|
fn Parser::expect_sym(self : Parser, s : String) -> Unit raise SyntaxError {
  if !self.is_sym(s) {
    raise self.error("expected '\{s}', found \{tok_text(self.peek())}")
  }
  self.pos += 1
}

///|
fn Parser::expect_ident(self : Parser) -> String raise SyntaxError {
  match self.peek() {
    Ident(s) if !keywords.contains(s) => {
      self.pos += 1
      s
    }
    t => raise self.error("expected a name, found \{tok_text(t)}")
  }
}

///|
fn Parser::expect_num(self : Parser) -> Int32 raise SyntaxError {
  match self.peek() {
    Num(s) => {
      self.pos += 1
      @string.parse_int(s) catch {
        _ => raise self.error("number too large")
      }
    }
    t => raise self.error("expected a number, found \{tok_text(t)}")
  }
}

///|
/// Whether the current token starts a command (so ends the previous one).
fn Parser::at_command(self : Parser) -> Bool {
  match self.peek() {
    Cmd(_) | Eof => true
    Ident(s) =>
      [
        "axiom", "def", "abbrev", "theorem", "opaque", "inductive", "mutual", "universe",
        "end",
      ].contains(s)
    _ => false
  }
}

// ---------------------------------------------------------------- levels

///|
fn succ_n(l : @kernel.Level, n : Int32) -> @kernel.Level {
  let mut r = l
  for _ in 0..<n {
    r = Succ(r)
  }
  r
}

///|
fn Parser::level(self : Parser) -> @kernel.Level raise SyntaxError {
  if self.is_kw("max") || self.is_kw("imax") {
    let is_max = self.is_kw("max")
    self.pos += 1
    let mut l = self.level_atom()
    l = if is_max {
      Max(l, self.level_atom())
    } else {
      IMax(l, self.level_atom())
    }
    while self.level_atom_start() {
      l = if is_max {
        Max(l, self.level_atom())
      } else {
        IMax(l, self.level_atom())
      }
    }
    return l
  }
  let mut l = self.level_atom()
  while self.is_sym("+") {
    self.pos += 1
    l = succ_n(l, self.expect_num())
  }
  l
}

///|
fn Parser::level_atom_start(self : Parser) -> Bool {
  match self.peek() {
    Num(_) => true
    Ident(s) => !keywords.contains(s)
    Sym("(") => true
    _ => false
  }
}

///|
fn Parser::level_atom(self : Parser) -> @kernel.Level raise SyntaxError {
  match self.peek() {
    Num(_) => succ_n(Zero, self.expect_num())
    Sym("(") => {
      self.pos += 1
      let l = self.level()
      self.expect_sym(")")
      l
    }
    Ident(u) if !keywords.contains(u) => {
      let ok = match self.allowed {
        Some(ps) => ps.contains(u)
        None => self.universes.contains(u)
      }
      if !ok {
        raise self.error(
          "unknown universe '\{u}': declare it with `universe \{u}` or `def name.{\{u}} …`",
        )
      }
      self.pos += 1
      if !self.used.contains(u) {
        self.used.push(u)
      }
      Param(u)
    }
    t => raise self.error("expected a universe level, found \{tok_text(t)}")
  }
}

///|
/// `Type` takes a level argument only if one clearly follows.
fn Parser::type_has_level(self : Parser) -> Bool {
  let is_univ = (s : String) => {
    match self.allowed {
      Some(ps) => ps.contains(s)
      None => self.universes.contains(s)
    }
  }
  match self.peek() {
    Num(_) => true
    Ident(s) => is_univ(s)
    Sym("(") =>
      match (self.peek_at(1), self.peek_at(2)) {
        (Ident("max" | "imax"), _) | (Num(_), _) => true
        (Ident(s), Sym("+" | ")")) => is_univ(s)
        _ => false
      }
    _ => false
  }
}

// ----------------------------------------------------------- expressions

///|
/// Shifts the loose bound variables (those ≥ depth) of e up by k.
fn lift(e : @kernel.Expr, k : Int32, depth~ : Int32 = 0) -> @kernel.Expr {
  if e.bvar_range <= depth {
    return e
  }
  match e.node {
    BVar(i) => @kernel.bvar(if i >= depth { i + k } else { i })
    App(f, a) => @kernel.app(lift(f, k, depth~), lift(a, k, depth~))
    Lam(name~, ty~, body~, info~) =>
      @kernel.lam(
        name,
        lift(ty, k, depth~),
        lift(body, k, depth=depth + 1),
        info,
      )
    Pi(name~, ty~, body~, info~) =>
      @kernel.pi(
        name,
        lift(ty, k, depth~),
        lift(body, k, depth=depth + 1),
        info,
      )
    Let(n, t, v, b) =>
      @kernel.let_in(
        n,
        lift(t, k, depth~),
        lift(v, k, depth~),
        lift(b, k, depth=depth + 1),
      )
    Proj(s, i, x) => @kernel.proj(s, i, lift(x, k, depth~))
    _ => e
  }
}

///|
fn Parser::expr(self : Parser) -> @kernel.Expr raise SyntaxError {
  if self.is_kw("fun") || self.is_sym("λ") {
    self.pos += 1
    let bs = self.binders(true)
    if bs.length() == 0 {
      raise self.error("expected a binder such as (x : A) after fun")
    }
    self.expect_sym("=>")
    let body = self.expr()
    return self.close(bs, body, false)
  }
  if self.is_sym("∀") || self.is_sym("Π") {
    self.pos += 1
    let bs = self.binders(true)
    if bs.length() == 0 {
      raise self.error("expected a binder such as (x : A) after ∀")
    }
    self.expect_sym(",")
    let body = self.expr()
    return self.close(bs, body, true)
  }
  if self.is_kw("let") {
    self.pos += 1
    let n = self.expect_ident()
    self.expect_sym(":")
    let t = self.expr()
    self.expect_sym(":=")
    let v = self.expr()
    if self.is_sym(";") || self.is_kw("in") {
      self.pos += 1
    } else {
      raise self.error("expected ';' after the value of let")
    }
    self.scope.push(n)
    let b = self.expr()
    self.scope.pop() |> ignore
    return @kernel.let_in(n, t, v, b)
  }
  // A Pi with a named binder: `(x : A) → B`, `{x : A} → B`, `[C] → B`.
  if self.binder_ahead() {
    let bs = self.binders(false)
    if !self.is_sym("→") {
      raise self.error("expected '→' after the binder")
    }
    self.pos += 1
    let body = self.expr()
    return self.close(bs, body, true)
  }
  let lhs = self.app()
  if self.is_sym("→") {
    self.pos += 1
    self.scope.push("")
    let rhs = self.expr()
    self.scope.pop() |> ignore
    return @kernel.pi("a", lhs, rhs, Default)
  }
  lhs
}

///|
/// Whether a binder group (rather than a parenthesized term) starts here.
fn Parser::binder_ahead(self : Parser) -> Bool {
  match self.peek() {
    Sym("{" | "⦃" | "[") => true
    Sym("(") => {
      let mut k = 1
      while self.peek_at(k) is Ident(s) && !keywords.contains(s) {
        k += 1
      }
      k > 1 && self.peek_at(k) is Sym(":")
    }
    _ => false
  }
}

///|
/// Parses binder groups `(x y : A) {z : B} [inst : C]`, pushing their names
/// on the scope (the caller pops them with `close`). With `bare`, a lone name
/// `x : A` is also accepted.
fn Parser::binders(
  self : Parser,
  bare : Bool,
) -> Array[Binder] raise SyntaxError {
  let bs : Array[Binder] = []
  while true {
    let (open, close, info) : (String, String, @kernel.BinderInfo) = match
      self.peek() {
      Sym("(") => ("(", ")", Default)
      Sym("{") => ("{", "}", Implicit)
      Sym("⦃") => ("⦃", "⦄", StrictImplicit)
      Sym("[") => ("[", "]", InstImplicit)
      Ident(s) if bare && bs.length() == 0 && !keywords.contains(s) => {
        // `fun x : A => b`
        let n = self.expect_ident()
        self.expect_sym(":")
        let ty = self.app_or_arrow_until_binder_end()
        self.scope.push(n)
        bs.push({ name: n, ty, info: Default, })
        return bs
      }
      _ => return bs
    }
    if open == "(" && !self.binder_ahead() {
      return bs
    }
    self.pos += 1
    let names = []
    if open == "[" && !(self.peek() is Ident(_) && self.peek_at(1) is Sym(":")) {
      names.push("inst")
    } else {
      while self.peek() is Ident(s) && !keywords.contains(s) {
        names.push(s)
        self.pos += 1
      }
      if names.length() == 0 {
        raise self.error("expected a binder name")
      }
      self.expect_sym(":")
    }
    let ty = self.expr()
    self.expect_sym(close)
    for i, n in names {
      bs.push({ name: n, ty: lift(ty, i), info, })
      self.scope.push(n)
    }
  }
  bs
}

///|
/// The type in `fun x : A => b`: everything up to `=>` or `,`.
fn Parser::app_or_arrow_until_binder_end(
  self : Parser,
) -> @kernel.Expr raise SyntaxError {
  self.expr()
}

///|
/// Wraps body in the binders (innermost last) and pops them off the scope.
fn Parser::close(
  self : Parser,
  bs : Array[Binder],
  body : @kernel.Expr,
  is_pi : Bool,
) -> @kernel.Expr {
  let mut e = body
  for i = bs.length() - 1; i >= 0; i = i - 1 {
    let b = bs[i]
    e = if is_pi {
      @kernel.pi(b.name, b.ty, e, b.info)
    } else {
      @kernel.lam(b.name, b.ty, e, b.info)
    }
    self.scope.pop() |> ignore
  }
  e
}

///|
fn Parser::atom_start(self : Parser) -> Bool {
  match self.peek() {
    Ident(s) =>
      !keywords.contains(s) || ["Sort", "Prop", "Type", "proj"].contains(s)
    Sym("(" | "@") => true
    BVarTok(_) | Num(_) | Str(_) => true
    _ => false
  }
}

///|
fn Parser::app(self : Parser) -> @kernel.Expr raise SyntaxError {
  let mut f = self.atom()
  while self.atom_start() && !self.binder_ahead() {
    f = @kernel.app(f, self.atom())
  }
  f
}

///|
fn Parser::atom(self : Parser) -> @kernel.Expr raise SyntaxError {
  match self.peek() {
    Sym("(") => {
      self.pos += 1
      let e = self.expr()
      self.expect_sym(")")
      e
    }
    Sym("@") => {
      self.pos += 1
      self.atom()
    }
    BVarTok(i) => {
      self.pos += 1
      @kernel.bvar(i)
    }
    Num(s) => {
      self.pos += 1
      @kernel.nat(
        @string.parse_bigint(s) catch {
          _ => @bigint.BigInt::from_int(0)
        },
      )
    }
    Str(s) => {
      self.pos += 1
      @kernel.str(s)
    }
    Ident("Prop") => {
      self.pos += 1
      @kernel.sort(Zero)
    }
    Ident("Sort") => {
      self.pos += 1
      @kernel.sort(self.level_atom())
    }
    Ident("Type") => {
      self.pos += 1
      if self.type_has_level() {
        @kernel.sort(Succ(self.level_atom()))
      } else {
        @kernel.sort(Succ(Zero))
      }
    }
    Ident("proj") => {
      self.pos += 1
      let s = self.expect_ident()
      let i = self.expect_num()
      let e = self.atom()
      @kernel.proj(s, i, e)
    }
    Ident(n) if !keywords.contains(n) => {
      self.pos += 1
      self.name_ref(n)
    }
    t => raise self.error("expected a term, found \{tok_text(t)}")
  }
}

///|
fn Parser::name_ref(
  self : Parser,
  n : String,
) -> @kernel.Expr raise SyntaxError {
  let levels : Array[@kernel.Level]? = if self.is_sym(".{") {
    self.pos += 1
    let ls = []
    if !self.is_sym("}") {
      ls.push(self.level())
      while self.is_sym(",") {
        self.pos += 1
        ls.push(self.level())
      }
    }
    self.expect_sym("}")
    Some(ls)
  } else {
    None
  }
  if levels is None {
    for i = self.scope.length() - 1; i >= 0; i = i - 1 {
      if self.scope[i] == n {
        return @kernel.bvar(self.scope.length() - 1 - i)
      }
    }
  }
  if self.pending.contains(n) {
    return @kernel.cnst(
      n,
      levels.unwrap_or(self.pending_levels.map(u => @kernel.Level::Param(u))),
    )
  }
  match self.env.get(n) {
    Some(c) =>
      match levels {
        Some(ls) => @kernel.cnst(n, ls)
        None if c.level_params.length() > 0 => {
          self.pos -= 1
          let ps = c.level_params.join(", ")
          raise self.error(
            "\{n} has universe parameters {\{ps}}: the kernel needs them explicitly, e.g. \{n}.{\{c.level_params.map(_ => "1").join(", ")}}",
          )
        }
        None => @kernel.cnst(n, [])
      }
    None => {
      self.pos -= 1
      raise self.error("unknown identifier '\{n}'")
    }
  }
}

// -------------------------------------------------------------- commands

///|
/// Parses `name.{u, v}?`: a declaration name and its universe parameters.
fn Parser::decl_name(self : Parser) -> String raise SyntaxError {
  let n = self.expect_ident()
  self.used.clear()
  self.allowed = None
  if self.is_sym(".{") {
    self.pos += 1
    let ps = []
    while self.peek() is Ident(u) && !keywords.contains(u) {
      ps.push(u)
      self.pos += 1
      if self.is_sym(",") {
        self.pos += 1
      }
    }
    self.expect_sym("}")
    self.allowed = Some(ps)
  }
  n
}

///|
fn Parser::decl_lparams(self : Parser) -> Array[String] {
  match self.allowed {
    Some(ps) => ps
    None => self.used.copy()
  }
}

///|
/// The next command, or None at the end of the input.
fn Parser::command(self : Parser) -> Command? raise SyntaxError {
  self.allowed = None
  self.used.clear()
  match self.peek() {
    Eof => None
    Ident("universe") => {
      self.pos += 1
      let us = []
      while self.peek() is Ident(u) && !keywords.contains(u) {
        us.push(u)
        if !self.universes.contains(u) {
          self.universes.push(u)
        }
        self.pos += 1
      }
      if us.length() == 0 {
        raise self.error("expected universe names")
      }
      Some(Universe(us))
    }
    Ident("axiom" | "def" | "abbrev" | "theorem" | "opaque" as kind) => {
      self.pos += 1
      let n = self.decl_name()
      let bs = self.binders(false)
      self.expect_sym(":")
      let ty0 = self.expr()
      let value = if kind == "axiom" {
        None
      } else {
        self.expect_sym(":=")
        Some(self.expr())
      }
      // `def f (x : A) : B := v` means `def f : (x : A) → B := fun (x : A) => v`
      let saved = bs.map(b => b)
      let ty = self.close(bs, ty0, true)
      for b in saved {
        self.scope.push(b.name)
      }
      let value = value.map(v => self.close(saved, v, false))
      Some(Decl(kind, n, self.decl_lparams(), ty, value))
    }
    Ident("inductive") => {
      let (lps, np, t, cs) = self.inductive([])
      Some(Inductive(lps, np, [t], [cs]))
    }
    Ident("mutual") => {
      self.pos += 1
      // Every type of the group can be named in every constructor.
      let names = []
      let mut k = 0
      while !(self.peek_at(k) is (Eof | Ident("end"))) {
        if self.peek_at(k) is Ident("inductive") &&
          self.peek_at(k + 1) is Ident(n) {
          names.push(n)
        }
        k += 1
      }
      let types = []
      let ctors = []
      let mut lps = []
      let mut np = 0
      while self.is_kw("inductive") {
        let (l, p, t, cs) = self.inductive(names)
        if types.length() > 0 && (l != lps || p != np) {
          raise self.error(
            "the types of a mutual block must have the same universe parameters and parameters",
          )
        }
        lps = l
        np = p
        types.push(t)
        ctors.push(cs)
      }
      if !self.is_kw("end") {
        raise self.error("expected 'inductive' or 'end'")
      }
      self.pos += 1
      Some(Inductive(lps, np, types, ctors))
    }
    Cmd(c) => {
      self.pos += 1
      Some(self.query(c))
    }
    t => raise self.error("expected a command, found \{tok_text(t)}")
  }
}

///|
/// `inductive T.{u} (params) : Type where | c : A → T | …`
fn Parser::inductive(
  self : Parser,
  group : Array[String],
) -> (
  Array[String],
  Int32,
  (String, @kernel.Expr),
  Array[(String, @kernel.Expr)],
) raise SyntaxError {
  self.pos += 1
  let n = self.decl_name()
  let explicit = self.allowed
  self.pending.clear()
  self.pending.push(n)
  for g in group {
    if !self.pending.contains(g) {
      self.pending.push(g)
    }
  }
  let params = self.binders(false)
  let sort = if self.is_sym(":") {
    self.pos += 1
    self.expr()
  } else {
    @kernel.sort(Succ(Zero))
  }
  if self.is_kw("where") {
    self.pos += 1
  }
  // Constructors are parsed with the type's universe parameters (also those
  // only used in constructors, unless they were given explicitly).
  let ctors = []
  while self.is_sym("|") {
    self.pos += 1
    let cn = self.expect_ident()
    let fields = self.binders(false)
    let result = if self.is_sym(":") {
      self.pos += 1
      self.expr()
    } else {
      // the type applied to the parameters
      let mut r = @kernel.cnst(n, [])
      for i in 0..<params.length() {
        r = @kernel.app(
          r,
          @kernel.bvar(fields.length() + params.length() - 1 - i),
        )
      }
      r
    }
    ctors.push((cn, self.close(fields, result, true)))
  }
  let lps = match explicit {
    Some(ps) => ps
    None => self.used.copy()
  }
  // Now that the universe parameters are known, fill them into the bare
  // references to the types being declared.
  self.pending_levels = lps
  let fill = (e : @kernel.Expr) => fill_levels(e, self.pending, lps)
  let ty = fill(self.close(params, sort, true))
  let saved = params
  let cs = ctors.map(c => {
    let (cn, cty) = c
    let mut e = fill(cty)
    for i = saved.length() - 1; i >= 0; i = i - 1 {
      let b = saved[i]
      e = @kernel.pi(b.name, fill(b.ty), e, Implicit)
    }
    ("\{n}.\{cn}", e)
  })
  self.pending.clear()
  (lps, params.length(), (n, ty), cs)
}

///|
/// Gives the bare constants `names` (types being declared, written without
/// levels) the universe parameters lps.
fn fill_levels(
  e : @kernel.Expr,
  names : Array[String],
  lps : Array[String],
) -> @kernel.Expr {
  match e.node {
    Const(n, []) if names.contains(n) && lps.length() > 0 =>
      @kernel.cnst(n, lps.map(u => @kernel.Level::Param(u)))
    App(f, a) =>
      @kernel.app(fill_levels(f, names, lps), fill_levels(a, names, lps))
    Lam(name~, ty~, body~, info~) =>
      @kernel.lam(
        name,
        fill_levels(ty, names, lps),
        fill_levels(body, names, lps),
        info,
      )
    Pi(name~, ty~, body~, info~) =>
      @kernel.pi(
        name,
        fill_levels(ty, names, lps),
        fill_levels(body, names, lps),
        info,
      )
    Let(n, t, v, b) =>
      @kernel.let_in(
        n,
        fill_levels(t, names, lps),
        fill_levels(v, names, lps),
        fill_levels(b, names, lps),
      )
    Proj(s, i, x) => @kernel.proj(s, i, fill_levels(x, names, lps))
    _ => e
  }
}

///|
fn Parser::two(self : Parser) -> (@kernel.Expr, @kernel.Expr) raise SyntaxError {
  let a = self.expr()
  self.expect_sym("≡")
  (a, self.expr())
}

///|
fn Parser::query(self : Parser, c : String) -> Command raise SyntaxError {
  match c {
    "#check" => Check(self.expr())
    "#whnf" => Whnf(self.expr())
    "#whnf_core" => WhnfCore(self.expr())
    "#steps" | "#reduce" => Steps(self.expr())
    "#tree" => Tree(self.expr())
    "#defeq" => {
      let (a, b) = self.two()
      Defeq(a, b)
    }
    "#print" =>
      if self.peek() is Ident("axioms") && self.peek_at(1) is Ident(_) {
        self.pos += 1
        PrintAxioms(self.expect_ident())
      } else {
        Print(self.expect_ident())
      }
    "#guard" => {
      let e = self.expr()
      self.expect_sym(":")
      Guard(e, self.expr())
    }
    "#guard_defeq" => {
      let (a, b) = self.two()
      GuardDefeq(a, b, true)
    }
    "#guard_not_defeq" => {
      let (a, b) = self.two()
      GuardDefeq(a, b, false)
    }
    "#guard_alpha" => {
      let (a, b) = self.two()
      GuardAlpha(a, b)
    }
    "#guard_prop" => GuardProp(self.expr(), true)
    "#guard_not_prop" => GuardProp(self.expr(), false)
    "#level" => {
      let a = self.level()
      let op = match self.peek() {
        Sym("≤" | "<=") => "≤"
        Sym("≡") => "="
        _ =>
          raise self.error(
            "expected ≤ or ≡ between the levels, as in #level u ≤ max u v",
          )
      }
      self.pos += 1
      LevelCmp(a, op, self.level())
    }
    "#fails" =>
      match self.command() {
        Some(inner) => Fails(inner)
        None => raise self.error("expected a command after #fails")
      }
    _ =>
      raise SyntaxError(
        "unknown command \{c} (try #check, #whnf, #steps, #defeq, #print, #tree)",
        self.toks[self.pos - 1].line,
        self.toks[self.pos - 1].col,
      )
  }
}

///|
/// Skips to the start of the next command after a syntax error.
fn Parser::recover(self : Parser) -> Unit {
  if !(self.peek() is Eof) {
    self.pos += 1
  }
  while !self.at_command() {
    self.pos += 1
  }
}
