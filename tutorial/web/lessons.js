// Interactive lessons for "Lean, as the kernel sees it".
// Each lesson is a list of blocks:
//   { html }                       prose
//   { code, caption?, env? }       an editable, runnable playground
//   { ex: { title, prompt, starter, check, solution, hint? }, env? }
//                                  an exercise: `check` runs after the learner's code
//   { quiz: { q, options, answer, explain } }
//   { surface: name }              surface Lean beside its pp.all kernel output
//   { ndjson: { file, from, to, lean, raw } }
//                                  raw lean4export NDJSON lines
//   { rh: true }                   live RH proof-spine loader
//   { spine: [...] }               5-layer interactive RH proof spine explorer
// Every `code`, `spine[].query`, `starter`, `check` and `solution` is validated
// against both the JS and wasm-gc builds by `tutorial/test.mjs`.

export const lessons = [
  // ===========================================================================
  // 0 · HOW LEAN CHECKS A PROOF
  // ===========================================================================
  {
    id: 'intro',
    title: '0 · How Lean checks a proof',
    blocks: [
      { html: `
<p class="lede">How can anyone trust a 300,000-line mathematical proof? Lean’s answer is architectural:
mathematicians and AI tactics can use arbitrarily complex search, automation, and notation to
<em>construct</em> a proof, because every finished declaration is stripped down to a tiny core
language and verified from scratch by a small, isolated type checker called the
<strong>kernel</strong>.</p>

<div class="pipeline">
  <div><strong>Surface Lean</strong><small>notation, implicits, typeclasses, tactics</small></div>
  <span>→</span>
  <div><strong>Elaborator</strong><small> ~250k lines · untrusted term builder</small></div>
  <span>→</span>
  <div><strong>Core declarations</strong><small>explicit DAGs in lean4export NDJSON</small></div>
  <span>→</span>
  <div class="trusted"><strong>Kernel</strong><small>~4k lines · trusted: ✓ or ✗</small></div>
</div>

<p>Only the kernel sits inside the trust boundary. A bug in <code>simp</code>, <code>linarith</code>,
or an LLM proof generator can fail to <em>find</em> a proof, and can emit a garbage term—but it
cannot make a false theorem pass, because the kernel re-checks every node. And because the kernel
is small, it has multiple independent implementations: Lean’s C++ kernel,
<a href="https://github.com/ammkrn/nanoda_lib" target="_blank" rel="noopener">nanoda</a> in Rust,
and <strong>MoonLean</strong> in MoonBit—which is running right now in your browser via WebAssembly.</p>

<div class="callout">
<strong>Where we’re headed:</strong> When Levent Alpöge released a formalised proof of the
<strong>Riemann Hypothesis</strong> in Lean (compressed to ~76,000 lines in
<a href="https://github.com/lsernau/grh-lean" target="_blank" rel="noopener">grh-lean</a>),
its top-level theorem compiled down to the same ten expression forms you are about to learn. In
the <strong>Finale</strong>, you will load that real RH proof spine into this browser tab, inspect
its kernel terms, and verify them live.
</div>

<h3>Propositions are types, proofs are programs</h3>
<p>The kernel has no special “proof checker” separate from its type checker. By the
<strong>Curry–Howard correspondence</strong>, a mathematical proposition is a <em>type</em>, and a
proof of that proposition is a <em>value</em> (term) of that type:</p>

<table class="tbl">
<tr><th>Logic</th><th>Kernel type</th><th>A proof term is…</th></tr>
<tr><td><em>P</em> implies <em>Q</em></td><td><code>P → Q</code></td><td>a function mapping proofs of <code>P</code> to proofs of <code>Q</code></td></tr>
<tr><td>for all <em>x : α</em>, <em>P x</em></td><td><code>(x : α) → P x</code></td><td>a dependent function returning a proof of <code>P x</code> for each <code>x</code></td></tr>
<tr><td><em>P</em> and <em>Q</em></td><td><code>And P Q</code></td><td>a pair built with <code>And.intro</code></td></tr>
<tr><td><em>a = b</em></td><td><code>Eq.{u} α a b</code></td><td><code>Eq.refl</code> once <code>a</code> and <code>b</code> compute to the same value</td></tr>
<tr><td>contradiction</td><td><code>False</code></td><td>uninhabited—an inductive type with zero constructors</td></tr>
</table>

<p>Every editor in this tutorial talks directly to the MoonLean kernel—no elaborator, no hidden
inference, and every argument explicit. Press <kbd>Run</kbd> (or <kbd>Ctrl/⌘ Enter</kbd>):</p>` },
      { code: `-- 1. Computation as proof: Nat.add 2 2 reduces to 4, so Eq.refl proves 2 + 2 = 4
theorem two_plus_two : Eq.{1} Nat (Nat.add 2 2) 4 := Eq.refl.{1} Nat 4

-- 2. Implication is function application (modus ponens)
theorem mp (p : Prop) (q : Prop) (hp : p) (hpq : p → q) : q := hpq hp

-- 3. Ask the kernel to infer a type (#check) or trace reduction (#steps)
#check mp
#steps Nat.add 2 2`,
        caption: 'Live MoonLean kernel in your browser. Edit any line and press Run.' },
      { html: `<p>A flawed proof is simply a type error. Put <code>#fails</code> before a command to
verify that the kernel rejects it:</p>` },
      { code: `#fails theorem bogus : Eq.{1} Nat (Nat.add 2 2) 5 := Eq.refl.{1} Nat 4
#fails theorem wishful (p : Prop) (q : Prop) (hp : p) : q := hp` },
      { ex: {
        title: 'Your first kernel proof',
        prompt: 'Prove transitivity of implication: given <code>hpq : p → q</code> and <code>hqr : q → r</code>, return a function from <code>hp : p</code> to <code>r</code>. Replace <code>?</code> and click <strong>Check</strong>.',
        starter: `theorem imp_trans (p : Prop) (q : Prop) (r : Prop)
    (hpq : p → q) (hqr : q → r) : p → r :=
  fun (hp : p) => ?`,
        check: `#guard imp_trans : (p : Prop) → (q : Prop) → (r : Prop) → (p → q) → (q → r) → p → r`,
        solution: `theorem imp_trans (p : Prop) (q : Prop) (r : Prop)
    (hpq : p → q) (hqr : q → r) : p → r :=
  fun (hp : p) => hqr (hpq hp)`,
        hint: 'Apply <code>hpq</code> to <code>hp</code> to get a <code>q</code>, then pass that to <code>hqr</code>.' } },
      { quiz: {
        q: 'A tactic has a bug and constructs an ill-typed proof term. What happens?',
        options: [
          'A false theorem can enter the library',
          'The kernel rejects the declaration with a type error',
          'Nothing—tactics are part of the trusted core',
          'The elaborator patches the proof with <code>sorry</code>'],
        answer: 1,
        explain: 'Tactics and the elaborator are completely outside the trusted computing base. Every term they build is checked from scratch by the kernel.' } },
    ],
  },

  // ===========================================================================
  // 1 · EXPRESSIONS & DE BRUIJN INDICES
  // ===========================================================================
  {
    id: 'expr',
    title: '1 · Expressions & de Bruijn DAGs',
    blocks: [
      { html: `
<p>Everything in Lean—programs, types, propositions, and proofs—is represented in the kernel by a
single datatype, <code>Expr</code>, with ten constructors. Let’s look at a real expression tree
first; press <kbd>Run</kbd> and hover over the pink <span class="tk-bvar">bvar</span> nodes:</p>` },
      { code: `#tree fun (f : Nat → Nat) (x : Nat) => f (f x)
#tree (α : Type) → α → α` },
      { html: `
<p>Two things stand out immediately:</p>
<ol>
<li><strong>No variable names at occurrences.</strong> Binder names like <code>f</code> and
<code>x</code> are kept only as pretty-printing hints. Variable references are
<strong>de Bruijn indices</strong> <code>bvar i</code> (written <code>#i</code> in the playground),
counting how many binders sit between the use and its binding site (<code>#0</code> is innermost).</li>
<li><strong>Arrows are dependent products.</strong> A plain function type <code>α → α</code> is
just <code>forallE (_ : α), α</code> where <code>#0</code> doesn’t appear in the body. That is why,
in <code>(α : Type) → α → α</code>, the second <code>α</code> is <code>#0</code> while the third
<code>α</code> is <code>#1</code>—it crosses the anonymous arrow binder!</li>
</ol>

<table class="tbl">
<tr><th>Kernel node</th><th>Syntax</th><th>Role</th></tr>
<tr><td><code>bvar i</code></td><td><code>x</code> or <code>#i</code></td><td>bound variable (<code>#0</code> = innermost enclosing binder)</td></tr>
<tr><td><code>fvar id</code></td><td><em>internal</em></td><td>free variable created when opening a binder during type checking</td></tr>
<tr><td><code>sort u</code></td><td><code>Prop</code>, <code>Type u</code>, <code>Sort u</code></td><td>universe level (next lesson)</td></tr>
<tr><td><code>const c us</code></td><td><code>c.{u, v}</code></td><td>reference to a constant in the environment</td></tr>
<tr><td><code>app f a</code></td><td><code>f a</code></td><td>single-argument application (<code>f a b</code> is <code>app (app f a) b</code>)</td></tr>
<tr><td><code>lam x A b</code></td><td><code>fun (x : A) => b</code></td><td>function abstraction (λ)</td></tr>
<tr><td><code>forallE x A B</code></td><td><code>(x : A) → B</code></td><td>dependent function type (Π / ∀)</td></tr>
<tr><td><code>letE x A v b</code></td><td><code>let x : A := v; b</code></td><td>local definition</td></tr>
<tr><td><code>lit</code></td><td><code>42</code>, <code>"hi"</code></td><td>primitive <code>Nat</code> (arbitrary precision) or <code>String</code> literal</td></tr>
<tr><td><code>proj S i e</code></td><td><code>proj S i e</code></td><td><em>i</em>-th field of single-constructor inductive <code>S</code></td></tr>
</table>

<h3>Alpha-equivalence for free, and hash-consed DAGs</h3>
<p>Because de Bruijn indices erase binder names, <code>fun x y => x</code> and
<code>fun a b => a</code> build the <em>exact same</em> expression. MoonLean
<strong>hash-conses</strong> every closed <code>Expr</code> into a global table so identical
subterms share a single pointer and integer ID—turning huge proof trees with repeated implicit
type arguments into compact directed acyclic graphs (DAGs).</p>` },
      { code: `#tree fun (x : Nat) (y : Nat) => x
#tree fun (a : Nat) (b : Nat) => a` },
      { ex: {
        title: 'Write combinators with raw de Bruijn indices',
        prompt: 'Replace each <code>?</code> with a number so <code>k</code> is <code>fun a b => a</code> and <code>s</code> is <code>fun f g x => f x (g x)</code>.',
        starter: `def k : Nat → Nat → Nat := fun (a : Nat) (b : Nat) => #?
def s : (Nat → Nat → Nat) → (Nat → Nat) → Nat → Nat :=
  fun (f : Nat → Nat → Nat) (g : Nat → Nat) (x : Nat) => #? #? (#? #?)`,
        check: `#guard_defeq k ≡ fun (a : Nat) (b : Nat) => a
#guard_defeq s ≡ fun (f : Nat → Nat → Nat) (g : Nat → Nat) (x : Nat) => f x (g x)`,
        solution: `def k : Nat → Nat → Nat := fun (a : Nat) (b : Nat) => #1
def s : (Nat → Nat → Nat) → (Nat → Nat) → Nat → Nat :=
  fun (f : Nat → Nat → Nat) (g : Nat → Nat) (x : Nat) => #2 #0 (#1 #0)`,
        hint: 'Count outward from the body: <code>x</code> is <code>#0</code>, <code>g</code> is <code>#1</code>, <code>f</code> is <code>#2</code>.' } },
      { html: `
<h3>Opening binders: instantiate, abstract, and fvars</h3>
<p>How does the kernel type-check inside <code>fun (x : A) => b</code> when <code>b</code> has a
loose <code>#0</code>? It creates a fresh free variable <code>fvar(x : A)</code>, calls
<strong>instantiate</strong> (<code>b[x]</code>, replacing <code>#0</code> with that
<code>fvar</code>), infers the body’s type, and calls <strong>abstract</strong> to turn
<code>fvar</code> back into <code>#0</code>. β-reduction <code>(fun x => b) v ⟶ b[v]</code> uses
the exact same <code>instantiate</code> routine. Outside a binder, a loose <code>#0</code> is
rejected:</p>` },
      { code: `#fails #check #0
#steps (fun (x : Nat) (y : Nat) => Nat.add x y) 10` },
      { quiz: {
        q: 'β-reducing <code>(fun (x : Nat) => fun (y : Nat) => #1) 5</code> yields…',
        options: ['<code>fun (y : Nat) => #1</code>', '<code>fun (y : Nat) => 5</code>', '<code>fun (y : Nat) => #0</code>', '<code>5</code>'],
        answer: 1,
        explain: 'Under the inner binder <code>y</code>, index <code>#0</code> is <code>y</code> and <code>#1</code> points to <code>x</code>. Instantiating replaces <code>#1</code> with <code>5</code>.' } },
    ],
  },

  // ===========================================================================
  // 2 · UNIVERSES & PREDICATIVITY
  // ===========================================================================
  {
    id: 'univ',
    title: '2 · Universes & imax',
    blocks: [
      { html: `
<p>If <code>Type</code> had type <code>Type</code>, Girard’s paradox (the type-theoretic cousin of
Russell’s paradox) would let you prove <code>False</code>. Lean avoids this with an infinite
hierarchy of universes <code>Sort 0</code>, <code>Sort 1</code>, <code>Sort 2</code>, …:</p>
<ul>
<li><code>Prop</code> is syntax for <code>Sort 0</code> (propositions).</li>
<li><code>Type u</code> is syntax for <code>Sort (u + 1)</code>, and bare <code>Type</code> means <code>Type 0</code> = <code>Sort 1</code>.</li>
<li>Every sort lives one step up: <code>Sort u : Sort (u + 1)</code>.</li>
</ul>` },
      { code: `#check Prop
#check Nat
#check Type
#check Eq.{1} Nat 0 0` },
      { html: `
<h3>Why <code>RiemannHypothesis : Prop</code> needs <code>imax</code></h3>
<p>What universe does a function type <code>(x : A) → B</code> live in when <code>A : Sort u</code>
and <code>B : Sort v</code>? For data types, it must be at least as large as both: <code>max u v</code>.
Wait—what about <code>∀ s : ℂ, …</code> in <code>RiemannHypothesis</code>? There <code>ℂ : Type</code>
(<code>Sort 1</code>), yet the whole universal statement must still be a proposition in
<code>Prop</code> (<code>Sort 0</code>)!</p>
<p>Lean solves both with a single level operator, <strong><code>imax u v</code></strong>:</p>
<p class="math"><code>imax u v = 0</code> if <code>v = 0</code>, and <code>max u v</code> otherwise.</p>
<p>Whenever the codomain <code>B</code> lands in <code>Prop</code> (<code>v = 0</code>), the entire
Π-type collapses to <code>Sort 0</code>, no matter how high <code>u</code> is. That makes
<code>Prop</code> <strong>impredicative</strong> while keeping <code>Type u</code> predicative:</p>` },
      { code: `#check (α : Type) → α → α
#check (α : Type 5) → Eq.{7} (Type 5) α α
universe u v
#level imax u 0 ≡ 0
#level imax u (v+1) ≡ max u (v+1)
#fails #level imax u v ≡ max u v` },
      { ex: {
        title: 'Predict the sort',
        prompt: 'Replace each <code>?</code> with the right universe number (<code>0</code>, <code>1</code>, or <code>2</code>). Remember: <code>Nat : Sort 1</code>, <code>Prop : Sort 1</code>, <code>Type : Sort 2</code>.',
        starter: `#guard (Nat → Nat) : Sort ?
#guard ((α : Type) → α) : Sort ?
#guard ((α : Type) → Eq.{2} Type α α) : Sort ?
#guard (Prop → Type) : Sort ?`,
        check: ``,
        solution: `#guard (Nat → Nat) : Sort 1
#guard ((α : Type) → α) : Sort 2
#guard ((α : Type) → Eq.{2} Type α α) : Sort 0
#guard (Prop → Type) : Sort 2`,
        hint: 'Compute <code>imax u v</code> where <code>A : Sort u</code> and <code>B : Sort v</code>. Only when <code>v = 0</code> does <code>imax</code> collapse to <code>0</code>.' } },
      { html: `
<h3>Explicit universe polymorphism</h3>
<p>The kernel performs zero universe inference. Polymorphic constants declare level parameters
<code>def id.{u} …</code>, and every reference supplies concrete level expressions
<code>id.{1}</code>. In surface Lean, the elaborator infers them behind the scenes:</p>` },
      { surface: 'implicit' },
      { ex: {
        title: 'Universe-polymorphic constant function',
        prompt: 'Define <code>const.{u, v}</code> taking <code>α : Sort u</code>, <code>β : Sort v</code>, <code>a : α</code>, <code>b : β</code> and returning <code>a</code>.',
        starter: `def const.{u, v} (α : Sort u) (β : Sort v) (a : α) (b : β) : α := ?`,
        check: `#guard_defeq const.{1, 0} Nat True 7 True.intro ≡ 7
#guard const.{2, 1} Type Nat Bool 0 : Type`,
        solution: `def const.{u, v} (α : Sort u) (β : Sort v) (a : α) (b : β) : α := a` } },
    ],
  },

  // ===========================================================================
  // 3 · TYPING & INFER
  // ===========================================================================
  {
    id: 'typing',
    title: '3 · Type inference in the kernel',
    blocks: [
      { html: `
<p>The heart of the kernel is one recursive function: <code>infer(e)</code> computes the type of
<code>e</code> and verifies every subterm along the way. Because kernel terms carry explicit
domains on every <code>fun</code> and explicit levels on every constant, <code>infer</code> never
guesses or unifies:</p>

<table class="tbl">
<tr><th>Expression</th><th>How <code>infer</code> computes its type</th></tr>
<tr><td><code>Sort u</code></td><td><code>Sort (u + 1)</code></td></tr>
<tr><td><code>c.{us}</code></td><td>look up <code>c</code>, check <code>|us|</code> matches, substitute <code>us</code> for <code>c</code>’s level params</td></tr>
<tr><td><code>fun (x : A) => b</code></td><td>verify <code>infer(A)</code> reduces to <code>Sort u</code>; open <code>x : A</code>; return <code>(x : A) → infer(b[x])</code></td></tr>
<tr><td><code>(x : A) → B</code></td><td><code>infer(A) ⟶ Sort u</code>, <code>infer(B[x]) ⟶ Sort v</code>; return <code>Sort (imax u v)</code></td></tr>
<tr><td><code>f a</code></td><td><code>infer(f)</code> reduces to <code>(x : A) → B</code>; verify <code>infer(a) ≡ A</code>; return <code>B[a]</code></td></tr>
<tr><td><code>let x : A := v; b</code></td><td>verify <code>infer(v) ≡ A</code>; return <code>infer(b[v])</code></td></tr>
</table>

<p>Notice the application rule <code>f a</code>: two things happen that plain syntax-directed type
checkers in ordinary programming languages don’t do:</p>
<ol>
<li><code>infer(f)</code> might be a defined constant or an unreduced type-level λ, so the kernel
reduces it to weak head normal form to expose <code>(x : A) → B</code>.</li>
<li>In dependent application, the return type <code>B[a]</code> <em>substitutes the value
<code>a</code> into the type</em>!</li>
</ol>` },
      { code: `abbrev Endo (α : Type) : Type := α → α
def applyEndo (f : Endo Nat) (n : Nat) : Nat := f n
#check applyEndo Nat.succ 4
#check fun (x : (fun (T : Type) => T) Nat) => Nat.succ x
#fails #check fun (x : 3) => x` },
      { html: `
<h3>Checking declarations</h3>
<p>When a file adds <code>def c : T := v</code> or <code>theorem t : P := h</code>, the kernel checks
that the signature is a valid sort (for <code>theorem</code>, specifically <code>Sort 0</code> =
<code>Prop</code>), runs <code>infer(v)</code>, and checks <code>infer(v) ≡ T</code>. Once a
<code>theorem</code> passes, the kernel never needs to unfold its proof term again.</p>` },
      { ex: {
        title: 'Write dependent combinators',
        prompt: 'Inhabit all three signatures. Note that <code>depApp</code> is dependent function application: <code>B</code> depends on <code>x : A</code>.',
        starter: `def comp (A : Type) (B : Type) (C : Type) : (B → C) → (A → B) → A → C := ?
def depApp (A : Type) (B : A → Type) (f : (x : A) → B x) (a : A) : B a := ?
theorem modus_ponens (p : Prop) (q : Prop) : p → (p → q) → q := ?`,
        check: `#guard_defeq comp Nat Nat Nat Nat.succ Nat.succ 0 ≡ 2
#guard depApp : (A : Type) → (B : A → Type) → ((x : A) → B x) → (a : A) → B a`,
        solution: `def comp (A : Type) (B : Type) (C : Type) : (B → C) → (A → B) → A → C :=
  fun (g : B → C) (f : A → B) (x : A) => g (f x)
def depApp (A : Type) (B : A → Type) (f : (x : A) → B x) (a : A) : B a :=
  f a
theorem modus_ponens (p : Prop) (q : Prop) : p → (p → q) → q :=
  fun (hp : p) (hpq : p → q) => hpq hp` } },
      { quiz: {
        q: 'Why does <code>#fails theorem five : Nat := 5</code> fail even though <code>5 : Nat</code>?',
        options: [
          'Theorems cannot use numerals',
          'A <code>theorem</code> requires its type to inhabit <code>Prop</code> (<code>Sort 0</code>), whereas <code>Nat : Sort 1</code>',
          '<code>5</code> is not in normal form',
          '<code>Nat</code> is an axiom'],
        answer: 1,
        explain: 'The kernel distinguishes <code>theorem</code> (whose statement must have sort <code>Prop</code>) from <code>def</code> (any sort).' } },
    ],
  },

  // ===========================================================================
  // 4 · DEFINITIONAL EQUALITY & LAZY DELTA
  // ===========================================================================
  {
    id: 'defeq',
    title: '4 · Definitional equality & lazy δ',
    blocks: [
      { html: `
<p>When does the kernel consider two types <code>T₁</code> and <code>T₂</code> “the same”
(<code>T₁ ≡ T₂</code>)? Whenever they compute to the same shape! That judgement—<strong>definitional
equality</strong>—lets <code>Eq.refl.{1} Nat 4</code> serve as a proof of <code>2 + 2 = 4</code>,
and in the Finale it is why a proof of <code>RiemannZetaZerosOnLine</code> directly checks against
Mathlib’s <code>RiemannHypothesis</code>.</p>

<table class="tbl">
<tr><th>Rule</th><th>What reduces / equates</th></tr>
<tr><td><strong>β</strong> (beta)</td><td><code>(fun x => b) a ⟶ b[a]</code></td></tr>
<tr><td><strong>δ</strong> (delta)</td><td>unfold a <code>def</code> / <code>abbrev</code> constant to its body</td></tr>
<tr><td><strong>ζ</strong> (zeta)</td><td><code>let x := v; b ⟶ b[v]</code></td></tr>
<tr><td><strong>ι</strong> (iota)</td><td>recursor on a constructor (Lesson 5) or <code>proj S i (S.mk …) ⟶ fieldᵢ</code></td></tr>
<tr><td><strong>η</strong> (eta)</td><td><code>(fun x => f x) ≡ f</code>, and structure η: <code>p ≡ S.mk (proj S 0 p) …</code></td></tr>
<tr><td><strong>Proof irrelevance</strong></td><td>if <code>P : Prop</code> and <code>h₁, h₂ : P</code>, then <code>h₁ ≡ h₂</code> unconditionally</td></tr>
<tr><td><strong>Nat kernel ops</strong></td><td><code>Nat.add</code>, <code>Nat.mul</code>, <code>Nat.pow</code>, … on literals evaluate in arbitrary-precision integer arithmetic</td></tr>
</table>

<p>Use <code>#steps</code> to watch the kernel reduce to <em>weak head normal form</em> (reducing
only at the outermost head), and <code>#defeq</code> to test conversion:</p>` },
      { code: `def square (n : Nat) : Nat := Nat.mul n n
#steps square 12
#defeq (fun (x : Nat) => Nat.succ x) ≡ Nat.succ
#defeq Or.inl True True True.intro ≡ Or.inr True True True.intro
#guard_not_defeq (fun (n : Nat) => Nat.add 0 n) ≡ (fun (n : Nat) => n)`,
        caption: 'Notice the last two lines: two <em>different</em> proofs of <code>Or True True</code> are defeq by proof irrelevance, while <code>0 + n</code> is stuck because <code>Nat.add</code> recurses on its second argument!' },
      { ex: {
        title: 'Definitional or propositional?',
        prompt: 'Replace each <code>?</code> with <code>defeq</code> or <code>not_defeq</code> so every check passes.',
        starter: `#guard_? (fun (n : Nat) => Nat.add n 0) ≡ (fun (n : Nat) => n)
#guard_? (fun (n : Nat) => Nat.add 0 n) ≡ (fun (n : Nat) => n)
#guard_? (fun (h : True) => h) ≡ (fun (h : True) => True.intro)
#guard_? (fun (b : Bool) => b) ≡ (fun (b : Bool) => Bool.true)
#guard_? (fun (p : Prod.{0,0} Nat Bool) => Prod.mk.{0,0} Nat Bool (proj Prod 0 p) (proj Prod 1 p)) ≡ (fun (p : Prod.{0,0} Nat Bool) => p)`,
        check: ``,
        solution: `#guard_defeq (fun (n : Nat) => Nat.add n 0) ≡ (fun (n : Nat) => n)
#guard_not_defeq (fun (n : Nat) => Nat.add 0 n) ≡ (fun (n : Nat) => n)
#guard_defeq (fun (h : True) => h) ≡ (fun (h : True) => True.intro)
#guard_not_defeq (fun (b : Bool) => b) ≡ (fun (b : Bool) => Bool.true)
#guard_defeq (fun (p : Prod.{0,0} Nat Bool) => Prod.mk.{0,0} Nat Bool (proj Prod 0 p) (proj Prod 1 p)) ≡ (fun (p : Prod.{0,0} Nat Bool) => p)`,
        hint: '<code>n + 0</code> reduces by ι; <code>0 + n</code> is stuck on <code>n</code>. <code>True : Prop</code> (proof irrelevance), <code>Bool : Type</code>. <code>Prod</code> is a single-constructor structure (structure η).' } },
      { html: `
<h3>Lazy δ: why Mathlib doesn’t blow up</h3>
<p>In Mathlib, unfolding every definition eagerly would expand <code>1 + 1 : ℝ</code> into tens of
thousands of quotient and Cauchy-sequence terms. Instead, every definition records a
<strong>reducibility hint</strong>: <code>abbrev</code> (unfold immediately), <code>opaque</code>
(never unfold), or <code>regular h</code> where height <code>h</code> is <code>1 + max</code> height
of definitions it calls. When comparing <code>f args ≡ g args'</code>:</p>
<ul>
<li>if <code>f == g</code>, the kernel <em>first</em> tries comparing <code>args ≡ args'</code> without unfolding <code>f</code> at all!</li>
<li>otherwise, it unfolds whichever side has the larger height <code>h</code> first, peeling layers down toward common definitions.</li>
</ul>` },
      { code: `def step1 (n : Nat) : Nat := Nat.succ n
def step2 (n : Nat) : Nat := step1 (step1 n)
#print step2
opaque locked : Nat := 42
#guard_not_defeq locked ≡ 42` },
      { quiz: {
        q: 'Why can the RH export omit the proofs of 8,000+ Mathlib lemmas (turning them into statement-only axioms) while still checking every definition and proof that mentions them?',
        options: [
          'The kernel ignores theorem types',
          'Proof irrelevance & opacity: theorems never δ-unfold, and any two proofs of the same <code>Prop</code> are definitionally equal',
          'Lean caches proofs on disk',
          '<code>Prop</code> has no constructors'],
        answer: 1,
        explain: 'A definition (like ℝ’s operations) can take a proof argument, e.g. that a sequence is Cauchy—but theorems never unfold and any two proofs of the same proposition are defeq, so the kernel never inspects the interior of another theorem’s proof!' } },
    ],
  },

  // ===========================================================================
  // 5 · INDUCTIVE TYPES, RECURSORS & STRUCTURES
  // ===========================================================================
  {
    id: 'induct',
    title: '5 · Inductive types & recursors',
    blocks: [
      { html: `
<p>The kernel has <em>no</em> built-in <code>match</code> expression and <em>no</em> recursive
<code>def</code>! Every data type, logical connective, and loop in Lean comes from
<strong>inductive declarations</strong>. When you declare an inductive type, the kernel validates it
and synthesises its <strong>recursor</strong> <code>T.rec</code> along with ι-reduction rules:</p>` },
      { code: `inductive N where
  | zero : N
  | succ : N → N
#print N.rec

def addN (m : N) (n : N) : N :=
  N.rec.{1} (fun (_ : N) => N) m (fun (_ : N) (prev : N) => N.succ prev) n
#steps addN (N.succ N.zero) (N.succ N.zero)` },
      { html: `
<p>Read <code>N.rec</code> carefully: for any <code>motive : N → Sort u</code>, supply a base value
for <code>zero</code> and a step function turning <code>motive a</code> into
<code>motive (succ a)</code>, and you get <code>motive t</code> for all <code>t : N</code>. When
<code>t</code> is <code>N.zero</code> or <code>N.succ a</code>, ι-reduction fires.</p>

<h3>Safety checks: strict positivity & subsingleton elimination</h3>
<p>Not every <code>inductive</code> is sound. The kernel enforces three guards:</p>
<ol>
<li><strong>Strict positivity:</strong> the type being defined cannot appear to the left of an arrow
in a constructor argument—otherwise <code>Bad.mk : (Bad → False) → Bad</code> would encode Curry’s
paradox and prove <code>False</code> in three lines!</li>
<li><strong>Universe bounds:</strong> constructor fields of a <code>Type u</code> inductive cannot
smuggle in larger universes like <code>Type (u+1)</code>.</li>
<li><strong>Eliminating out of <code>Prop</code>:</strong> if <code>Or P Q : Prop</code> could
eliminate into <code>Bool : Type</code>, extracting which side held would violate proof irrelevance
(<code>Bool.true ≡ Bool.false</code>!). So <code>Prop</code> inductives only eliminate into
<code>Prop</code>—<em>unless</em> they have at most one constructor whose non-parameter fields are
all proofs (<strong>subsingleton elimination</strong>, allowing <code>And</code>, <code>Eq</code>,
and <code>False</code> to eliminate into any universe).</li>
</ol>` },
      { code: `#fails inductive Curry : Prop where
  | mk : (Curry → False) → Curry
#fails inductive TooBig : Type where
  | mk : Type → TooBig
#print Or.rec
#print False.rec`,
        caption: 'Compare <code>Or.rec</code> (motive fixed to <code>Prop</code>) with <code>False.rec.{u}</code> (eliminates into any <code>Sort u</code> with zero minor premises!).' },
      { html: `
<h3>Structures & primitive projections</h3>
<p>A <code>structure</code> (such as <code>Prod</code>, Mathlib’s <code>Complex</code>, or the RH
proof’s 30-field <code>Data P</code> bundle) is simply a one-constructor inductive with no indices,
unlocked for fast field access via <code>proj S i e</code>:</p>` },
      { surface: 'structure' },
      { ex: {
        title: 'Define list length via a recursor',
        prompt: 'Complete the <code>cons</code> constructor of polymorphic lists <code>L.{u}</code>, then implement <code>len</code> using <code>L.rec</code>.',
        starter: `inductive L.{u} (α : Type u) : Type u where
  | nil : L α
  | cons : ?
def len (xs : L.{0} Nat) : Nat := ?`,
        check: `#guard_defeq len (L.cons.{0} Nat 10 (L.cons.{0} Nat 20 (L.nil.{0} Nat))) ≡ 2`,
        solution: `inductive L.{u} (α : Type u) : Type u where
  | nil : L α
  | cons : α → L α → L α
def len (xs : L.{0} Nat) : Nat :=
  L.rec.{1, 0} Nat (fun (_ : L.{0} Nat) => Nat) 0
    (fun (_ : Nat) (_ : L.{0} Nat) (ih : Nat) => Nat.succ ih) xs`,
        hint: 'Run <code>#print L.rec</code> first! Its universe levels are <code>.{motive_univ, u}</code> = <code>.{1, 0}</code>, and the <code>cons</code> minor premise receives <code>(head : Nat) (tail : L Nat) (ih : Nat)</code>.' } },
    ],
  },

  // ===========================================================================
  // 6 · EQUALITY, TACTICS & PROOF TERMS
  // ===========================================================================
  {
    id: 'props',
    title: '6 · Equality, rewrites & tactics',
    blocks: [
      { html: `
<p>How does rewriting <code>rw [h]</code> work when the kernel has no “rewrite” instruction?
Through one 2-line inductive family—<strong>equality</strong>:</p>
<pre>inductive Eq.{u} {α : Sort u} (a : α) : α → Prop where
  | refl : Eq a a</pre>
<p>Here <code>a : α</code> is a fixed parameter, while the second <code>α</code> is an
<em>index</em>—forcing the sole constructor <code>Eq.refl a</code> to have type <code>Eq a a</code>.
Its generated recursor <code>Eq.rec</code> says: if <code>motive a (refl a)</code> holds and you
hand me a proof <code>h : Eq a b</code>, I give you <code>motive b h</code>. That is Leibniz’s law
of substitution of equals for equals!</p>` },
      { code: `#print Eq.rec
theorem symm.{u} (α : Sort u) (a : α) (b : α) (h : Eq.{u} α a b) : Eq.{u} α b a :=
  Eq.rec.{0, u} α a (fun (x : α) (_ : Eq.{u} α a x) => Eq.{u} α x a) (Eq.refl.{u} α a) b h` },
      { html: `
<h3>Tactics disappear before the kernel</h3>
<p>When you write <code>by rw [h]; simp; ring</code> or <code>by grind</code> in Lean, those tactics
run in the elaborator and emit an explicit functional term built from <code>Eq.rec</code>,
<code>congrArg</code>, and algebraic lemmas. Look at actual Lean 4 <code>pp.all</code> output:</p>` },
      { surface: 'tactic' },
      { surface: 'eqrec' },
      { ex: {
        title: 'Prove congrArg from Eq.rec',
        prompt: 'Prove that if <code>h : Eq.{1} α a b</code>, then <code>Eq.{1} β (f a) (f b)</code>—the primitive lemma behind nearly every tactic rewrite.',
        starter: `theorem cong (α : Type) (β : Type) (f : α → β) (a : α) (b : α) (h : Eq.{1} α a b) :
    Eq.{1} β (f a) (f b) := ?`,
        check: `#guard cong : (α : Type) → (β : Type) → (f : α → β) → (a : α) → (b : α) → Eq.{1} α a b → Eq.{1} β (f a) (f b)`,
        solution: `theorem cong (α : Type) (β : Type) (f : α → β) (a : α) (b : α) (h : Eq.{1} α a b) :
    Eq.{1} β (f a) (f b) :=
  Eq.rec.{0, 1} α a (fun (x : α) (_ : Eq.{1} α a x) => Eq.{1} β (f a) (f x)) (Eq.refl.{1} β (f a)) b h`,
        hint: 'Pick motive <code>fun (x : α) (_ : Eq.{1} α a x) => Eq.{1} β (f a) (f x)</code>; at <code>x = a</code>, <code>Eq.refl.{1} β (f a)</code> proves it.' } },
      { quiz: {
        q: 'In <code>theorem t : 2 ^ 16 = 65536 := rfl</code>, how is the arithmetic verified?',
        options: [
          'The <code>rfl</code> tactic computes it and passes an axiom to the kernel',
          'The proof term is literally <code>Eq.refl Nat 65536</code>, forcing the kernel to verify <code>Nat.pow 2 16 ≡ 65536</code> itself',
          'Lean shells out to GMP during elaboration only',
          'It is accepted syntactically'],
        answer: 1,
        explain: '<code>Eq.refl Nat 65536</code> has inferred type <code>65536 = 65536</code>. To accept it at expected type <code>2 ^ 16 = 65536</code>, the kernel itself must verify <code>2 ^ 16 ≡ 65536</code>.' } },
    ],
  },

  // ===========================================================================
  // 7 · QUOTIENTS, AXIOMS & THE TRUST BOUNDARY
  // ===========================================================================
  {
    id: 'quot',
    title: '7 · Quotients, axioms & trust',
    blocks: [
      { html: `
<p>Real numbers ℝ (and hence ℂ and <code>riemannZeta</code>) are constructed in Mathlib as Cauchy
sequences <em>modulo</em> equivalence—two sequences whose difference tends to zero represent the
<em>exact same</em> real number. Inductive types can’t identify distinct constructors, so Lean’s
kernel includes one small built-in module, <code>init_quot</code>, adding <code>Quot</code>,
<code>Quot.mk</code>, <code>Quot.lift</code>, and <code>Quot.ind</code> with the computation rule
<code>Quot.lift f h (Quot.mk r a) ⟶ f a</code>:</p>` },
      { code: `#check Quot.lift.{1, 1}
#steps Quot.lift.{1, 1} Nat (fun (a : Nat) (b : Nat) => True) Nat (fun (_ : Nat) => 99)
  (fun (a : Nat) (b : Nat) (_ : True) => Eq.refl.{1} Nat 99)
  (Quot.mk.{1} Nat (fun (a : Nat) (b : Nat) => True) 41)
-- whereas lifting a function that distinguishes equivalent inputs is rejected:
#fails #check Quot.lift.{1, 1} Nat (fun (a : Nat) (b : Nat) => True) Nat (fun (x : Nat) => x)
  (fun (a : Nat) (b : Nat) (_ : True) => Eq.refl.{1} Nat a)` },
      { html: `
<h3>The three standard axioms—and how cheating is caught</h3>
<p>Beyond inductives and quotients, classical mathematics in Lean rests on exactly <strong>three
axioms</strong>:</p>
<ul>
<li><code>propext : (a ↔ b) → a = b</code> (equivalent propositions are equal);</li>
<li><code>Quot.sound : r a b → Quot.mk r a = Quot.mk r b</code> (related elements map to equal quotient values—from which <code>funext</code> is <em>proved</em> as a theorem!);</li>
<li><code>Classical.choice : Nonempty α → α</code> (the axiom of choice, yielding excluded middle and non-computable inverses on ℝ/ℂ).</li>
</ul>

<p>Wait: to the kernel, an <code>axiom</code> is <em>any</em> constant declared with a type and no
value! Even Lean’s unfinished-proof placeholder <code>sorry</code> elaborates to an axiom
<code>sorryAx</code>. Watch what happens if someone slips in an axiom—and how
<code>#print axioms</code> catches it immediately by walking the transitive constant graph:</p>` },
      { code: `axiom cheat_rh : Prop
axiom trust_me : cheat_rh
theorem fake_rh : cheat_rh := trust_me
#print axioms fake_rh
#print axioms funext
#print axioms Nat.add` },
      { ex: {
        title: 'Lift a function & audit an inconsistent axiom',
        prompt: '1) Define <code>collapse : Quot.{1} Nat rel → Bool</code> sending every equivalence class to <code>Bool.true</code> via <code>Quot.lift</code>.<br>2) Show why a single bad axiom <code>oops : False</code> destroys everything: prove <code>0 = 1</code> with <code>False.rec</code>.',
        starter: `def rel : Nat → Nat → Prop := fun (a : Nat) (b : Nat) => True
def collapse : Quot.{1} Nat rel → Bool := ?

axiom oops : False
theorem zero_eq_one : Eq.{1} Nat 0 1 := ?`,
        check: `#guard_defeq collapse (Quot.mk.{1} Nat rel 7) ≡ Bool.true
#guard zero_eq_one : Eq.{1} Nat 0 1
#print axioms zero_eq_one`,
        solution: `def rel : Nat → Nat → Prop := fun (a : Nat) (b : Nat) => True
def collapse : Quot.{1} Nat rel → Bool :=
  Quot.lift.{1, 1} Nat rel Bool (fun (_ : Nat) => Bool.true)
    (fun (a : Nat) (b : Nat) (_ : rel a b) => Eq.refl.{1} Bool Bool.true)

axiom oops : False
theorem zero_eq_one : Eq.{1} Nat 0 1 :=
  False.rec.{0} (fun (_ : False) => Eq.{1} Nat 0 1) oops`,
        hint: 'For <code>zero_eq_one</code>, <code>False.rec.{0}</code> takes only the motive <code>fun (_ : False) => Eq.{1} Nat 0 1</code> and the proof <code>oops : False</code>.' } },
    ],
  },

  // ===========================================================================
  // 8 · FROM SURFACE LEAN TO LEAN4EXPORT
  // ===========================================================================
  {
    id: 'elab',
    title: '8 · Surface Lean → NDJSON',
    blocks: [
      { html: `
<p>Before we open the real Riemann Hypothesis proof, you need to recognize four fingerprints the
elaborator leaves on every real-world Lean proof term:</p>
<ol>
<li><strong>Typeclasses become dictionary arguments:</strong> writing <code>x + y</code> on
<code>Real</code> elaborates to <code>@HAdd.hAdd Real Real Real instHAddReal x y</code>, threading
algebraic structure records explicitly into every arithmetic node.</li>
<li><strong>Pattern matching & recursion compile to <code>match_1</code> + <code>brecOn</code>:</strong>
there are no pattern-match expressions in the kernel; each <code>match</code> becomes a helper
definition built from <code>casesOn</code>, and structural recursion compiles to
<code>Nat.brecOn</code> (ultimately <code>Nat.rec</code>).</li>
<li><strong>Sub-proofs are hoisted into <code>_proof_k</code> & <code>_simp_k</code> theorems:</strong>
to keep terms small and cacheable, the elaborator lifts side-goals proved by <code>simp</code>,
<code>linarith</code>, or <code>grind</code> into standalone auxiliary theorems!</li>
<li><strong><code>lean4export</code> emits hash-consed NDJSON:</strong> names (<code>in</code>),
levels (<code>il</code>), and expressions (<code>ie</code>) are emitted once by integer ID, so DAG
sharing is preserved on the wire.</li>
</ol>` },
      { surface: 'numerals' },
      { surface: 'structural' },
      { surface: 'proof_aux' },
      { code: `-- Follow Lean's real Nat.add all the way down to Nat.rec:
#print Nat.add
#print Nat.add.match_1
#anatomy Nat.add`,
        caption: 'Try the new <code>#anatomy</code> command: it inspects a constant’s hash-consed DAG size, node-kind breakdown, and dependencies.' },
      { ndjson: {
        file: 'basic',
        from: 2,
        to: 17,
        lean: `theorem test01 (P : Prop) : P → P :=\n  fun h => h`,
        raw: `{"in":1,"str":{"pre":0,"str":"test01"}}
{"in":2,"str":{"pre":0,"str":"P"}}
{"ie":0,"sort":0}
{"in":3,"str":{"pre":0,"str":"a"}}
{"in":4,"str":{"pre":3,"str":"_@"}}
{"in":5,"str":{"pre":4,"str":"_internal"}}
{"in":6,"str":{"pre":5,"str":"_hyg"}}
{"in":7,"num":{"i":0,"pre":6}}
{"bvar":0,"ie":1}
{"bvar":1,"ie":2}
{"forallE":{"binderInfo":"default","body":2,"name":7,"type":1},"ie":3}
{"forallE":{"binderInfo":"default","body":3,"name":2,"type":0},"ie":4}
{"in":8,"str":{"pre":0,"str":"h"}}
{"ie":5,"lam":{"binderInfo":"default","body":1,"name":8,"type":1}}
{"ie":6,"lam":{"binderInfo":"default","body":5,"name":2,"type":0}}
{"thm":{"all":[1],"levelParams":[],"name":1,"type":4,"value":6}}` } },
      { quiz: {
        q: 'When you inspect a large theorem in the RH export and see <code>New.grh._proof_1_5</code> and <code>star_inequality.match_1_1</code>, where did they come from?',
        options: [
          'The human authors wrote them by hand',
          'The elaborator hoisted tactic side-proofs and pattern matches into standalone kernel declarations',
          'The kernel invented them while checking',
          'They are axioms'],
        answer: 1,
        explain: 'The elaborator compiles <code>match</code>/destructuring into <code>match_*</code> definitions and hoists tactic sub-proofs into <code>_proof_*</code> / <code>_simp_*</code> theorems, each checked independently by the kernel.' } },
    ],
  },

  // ===========================================================================
  // 9 · FINALE: INSIDE THE RIEMANN HYPOTHESIS PROOF
  // ===========================================================================
  {
    id: 'finale',
    title: '9 · Finale: Inside the RH proof',
    blocks: [
      { html: `
<p class="lede">Everything is in place. Let’s look inside the real formalised proof of the Riemann
Hypothesis (<a href="https://github.com/lsernau/grh-lean" target="_blank" rel="noopener">grh-lean</a>,
76,000 lines of Lean, 204,583 exported declarations) and watch the MoonLean kernel verify its
entire five-theorem mathematical spine right here in your browser.</p>

<h3>How we fit the spine of a 5 GB export into 7.4 MB</h3>
<p>The full uncompressed NDJSON export of the proof is 5.17 GB—native MoonLean checks all 204,583
declarations in under a minute, far too much memory for a browser tab. But remember
<strong>Lesson 4 (proof irrelevance &amp; theorem opacity)</strong>: because theorem bodies never
δ-unfold, we can slice the export cleanly!</p>
<ul>
<li>We keep <strong>100% of the definitions, structures, inductives, and quotients</strong> needed to
state <code>RiemannHypothesis</code> and the proof’s admissible-data bundle <code>Data P</code>
(ℕ, ℤ, ℚ, ℝ, ℂ, <code>riemannZeta</code>, Dirichlet characters, L-functions, …).</li>
<li>We keep the <strong>complete, unedited kernel proof terms</strong> (<code>thm</code>
declarations + all 22 of their <code>_proof_*</code>, <code>_simp_*</code>, and
<code>match_*</code> auxiliaries—<strong>31 real theorems total</strong>) for the entire five-step
deductive spine in <code>Main.lean</code> and <code>New/Main.lean</code>!</li>
<li>The 8,371 deeper Mathlib and analytic-endgame lemmas they call (such as Theorems A, B, C and
Landau’s lemma) are included with their exact types as statement-only axioms, tracked separately by
<code>#print axioms</code>.</li>
</ul>

<p>Click <strong>Load &amp; check RH proof spine</strong> below (~6 seconds in WebAssembly):</p>` },
      { rh: true },
      { html: `
<h3>1. Mathlib’s statement, and definitional equality at the finish line</h3>
<p>First, inspect Mathlib’s official <code>RiemannHypothesis</code> side-by-side with the proof’s
own <code>RiemannZetaZerosOnLine</code>, and verify the top-level theorem
<code>riemannHypothesis</code>:</p>` },
      { env: 'rh', code: `#print RiemannHypothesis
#print riemannHypothesis
#defeq RiemannHypothesis ≡ RiemannZetaZerosOnLine
#print axioms riemannHypothesis`,
        caption: 'Look at <code>#print riemannHypothesis</code>: its entire value is the 3-node application <code>New.zeta_zeros_on_line New.grh</code>! Its inferred type is <code>RiemannZetaZerosOnLine</code>, which passes because lazy δ confirms <code>RiemannHypothesis ≡ RiemannZetaZerosOnLine</code>.' },

      { html: `
<h3>2. Walking the 5-step mathematical spine</h3>
<p>What is actually inside <code>New.zeta_zeros_on_line</code> and <code>New.grh</code>? Click
through all five layers of the real proof spine below—from the 3-node finish line down to the
11,747-node heart of Alpöge’s argument, the <strong>star inequality (⋆)</strong>—comparing the
authors’ surface Lean with what the kernel actually receives and checks:</p>` },
      { spine: [
        {
          step: 'Layer 1 · Finish line',
          name: 'riemannHypothesis',
          badge: '3 DAG nodes',
          file: 'Main.lean',
          summary: 'Applies functional-equation symmetry (<code>New.zeta_zeros_on_line</code>) to half-plane non-vanishing of Dirichlet L-functions (<code>New.grh</code>).',
          lean: `theorem riemannHypothesis : RiemannHypothesis :=
  New.zeta_zeros_on_line New.grh

theorem riemannZeta_eq_zero_re : RiemannZetaZerosOnLine :=
  riemannHypothesis

theorem LFunction_eq_zero_re : DirichletLZerosOnLine :=
  New.zeros_on_line New.grh`,
          notes: [
            '<strong>Pure modus ponens:</strong> <code>app (const New.zeta_zeros_on_line) (const New.grh)</code>—just 3 expression nodes!',
            '<strong>Conversion check:</strong> <code>infer</code> yields <code>RiemannZetaZerosOnLine</code>; lazy δ unfolds both definitions and sees identical <code>forallE</code> binders over <code>Complex</code>.',
            '<strong>GRH comes along for free:</strong> <code>Main.lean</code> simultaneously proves <code>LFunction_eq_zero_re</code> (Generalized RH for all Dirichlet L-functions).'
          ],
          query: `#anatomy riemannHypothesis
#print LFunction_eq_zero_re`
        },
        {
          step: 'Layer 2 · Symmetry',
          name: 'New.zeta_zeros_on_line',
          badge: '605 DAG nodes',
          file: 'New/Main.lean',
          summary: 'Uses the completed ζ functional equation Λ(s) = Λ(1 − s) so non-vanishing for Re(s) > ½ forces every non-trivial zero onto Re(s) = ½.',
          lean: `lemma New.zeta_zeros_on_line
    (h : DirichletLNonvanishingRightOfHalf) :
    RiemannZetaZerosOnLine := fun s ↦ by
  obtain _ := h 1 1 s, h 1 1 (1 - s),
    @Nat.or_exists_add_one, riemannZeta_zero
  simp_all
  grind [riemannZeta_def_of_ne_zero,
    completedRiemannZeta_one_sub,
    Complex.Gammaℝ_eq_zero_iff]`,
          notes: [
            '<strong>Evaluating at <em>s</em> and <em>1 − s</em>:</strong> instantiates <code>h</code> at modulus <code>1</code>, trivial character <code>1</code>, for both <code>s</code> and <code>1 - s</code>.',
            '<strong>Where <code>grind</code> went:</strong> the SMT-style <code>grind</code> tactic disappeared completely—leaving 461 <code>app</code> nodes calling <code>completedRiemannZeta_one_sub</code>, <code>Complex.Gammaℝ_eq_zero_iff</code> (ruling out trivial zeros −2, −4, …), and linear-arithmetic certificates.',
            '<strong>21× DAG compression:</strong> 605 unique nodes represent an unshared tree of 13,027 nodes.'
          ],
          query: `#anatomy New.zeta_zeros_on_line
#check New.zeta_zeros_on_line._proof_1_2`
        },
        {
          step: 'Layer 3 · Half-plane GRH',
          name: 'New.grh',
          badge: '1,493 DAG nodes',
          file: 'New/Main.lean',
          summary: 'Proves L(s, χ) ≠ 0 for Re(s) > ½ by passing to modulus N₀ = 18480·q, picking a square-root-of-1 residue class 9240·q − 1, and invoking Landau’s oscillation lemma.',
          lean: `lemma New.grh : DirichletLNonvanishingRightOfHalf :=
  fun q _ χ ρ hρ pole zero ↦ by
  set ε := (ρ.re ⊓ 1 - 2⁻¹) / 51
  have induced : entireL (χ.changeLevel
      (dvd_mul_left q 18480)) ρ = 0 := by
    rw [entireL]
    grind [LFunction_changeLevel, changeLevel_eq_one_iff]
  refine entireL_ne_zero_of_primeError_le
    (β := 8 * ε + 2⁻¹) (by grind)
    (.of_mul_eq_one (9240 * q - 1) …)
    (fun d h ↦ ⟨…, eventually_primeError_le_rpow P (by grind)⟩)
    ρ (by grind) _ induced`,
          notes: [
            '<strong>3 <code>letE</code> nodes:</strong> <code>set ε := …</code>, <code>have induced := …</code>, and <code>let P := …</code> become actual kernel <code>letE</code> bindings.',
            '<strong>9 hoisted helper theorems:</strong> every <code>by grind</code> and <code>by simp</code> block was lifted into <code>New.grh._proof_1_*</code> and <code>New.grh._simp_1_*</code>, all verified by the kernel.',
            '<strong>105× DAG compression:</strong> 1,493 DAG nodes represent 156,130 tree nodes.'
          ],
          query: `#anatomy New.grh
#print New.grh._proof_1_5`
        },
        {
          step: 'Layer 4 · Prime error',
          name: 'eventually_primeError_le_rpow',
          badge: '5,319 DAG nodes',
          file: 'New/Main.lean',
          summary: 'Slides the secondary scale log x₁ into a polar window where auxiliary prime errors cancel, turning the star inequality into R_{N₀}(x) ≤ x^(8ε − ½).',
          lean: `lemma eventually_primeError_le_rpow (P : Parameters) {ε : ℝ}
    (h : 0 < ε / 6 ∧ ε < 1 / 100) :
    ∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1) := by
  filter_upwards [h.elim (exists_data P), …] with x ⟨D, …⟩ W
  …
  let D' := {D with logX₁ := u, scale := by grw [b, l] <;> grind}
  calc primeError P.d P.N₀ D.x = … := by simp [remainder_eq, …]
    _ ≤ D'.logB ^ 2 * D'.budget / D'.m / D'.a / #D.thick
        + exp (-(1e6 * D.logX)) := by grw [star_inequality, w]
    _ ≤ _ := D'.le_of_hasLogBound (by grind)`,
          notes: [
            '<strong>Structure update in the wild:</strong> <code>{D with logX₁ := u, scale := …}</code> elaborates to rebuilding the <code>Data.mk</code> constructor from primitive projections of <code>D</code>, replacing only <code>logX₁</code> and its proof field <code>scale</code>!',
            '<strong><code>match_1_2</code> + 8 proof helpers:</strong> destructuring <code>⟨D, …⟩</code> and <code>⟨u, ⟨a, b⟩, w⟩</code> compiles into <code>Exists.casesOn</code> / <code>And.casesOn</code>.',
            '<strong>Calls <code>star_inequality</code>:</strong> see <code>provedDeps</code> in the anatomy card below.'
          ],
          query: `#anatomy eventually_primeError_le_rpow
#check Data.mk`
        },
        {
          step: 'Layer 5 · Heart: (⋆)',
          name: 'star_inequality',
          badge: '11,747 DAG nodes',
          file: 'New/Main.lean',
          summary: 'The core inequality m · remainder ≤ (log b)² · budget: upper covolume bounds (Theorems A+B) collide with lower height/product-formula bounds (Theorem C), and mainHeight cancels!',
          lean: `lemma star_inequality {P} {D : Data P} :
    D.m * D.remainder ≤ D.logB ^ 2 * D.budget :=
  D.exists_family_covolumeSq_le.elim
    fun n ⟨y, i, big, ⟨δ, index, I⟩, short⟩ ↦ by
  set d := (D.rowDim : ℝ)
  set L := D.logB * D.budget
  set h := D.mainHeight - D.m * D.remainder + L with def_h
  …
  have both : d * (D.mainHeight - 3 * L) ≤ d * (D.mainHeight
      - D.m * D.remainder + L + …) := calc
    _ ≤ d * h + (d - n) * -h + 2 * δ :=
        (integral_forms_long i big I short).trans_eq (by ring)
    …
  -- divide by d; mainHeight cancels!
  calc D.m * D.remainder ≤ 4 * L + … := by
        linarith [le_of_mul_le_mul_left both d0]
    _ ≤ _ := D.le_of_hasLogBound`,
          notes: [
            '<strong>150× DAG compression:</strong> 11,747 unique kernel nodes represent an unshared tree of <strong>1,761,210 nodes</strong>—without hash-consing, even this 25-line lemma would be nearly two million AST nodes!',
            '<strong>Where <code>ring</code>, <code>field</code>, and <code>linarith</code> went:</strong> they became chains of <code>Mathlib.Tactic.Ring</code>, <code>FieldSimp</code>, and linear combination lemmas glued together by 11,173 <code>app</code> nodes.',
            '<strong>Typeclass scale checker:</strong> the final step <code>D.le_of_hasLogBound</code> uses typeclass synthesis (<code>Data.HasLogBound</code>) to discharge asymptotic monomial bounds automatically.'
          ],
          query: `#anatomy star_inequality
#check star_inequality
#check Data.le_of_hasLogBound`
        }
      ] },

      { env: 'rh', ex: {
        title: 'Re-prove the finish-line theorems in the RH environment',
        prompt: 'Using the verified <code>New.zeta_zeros_on_line</code>, <code>New.zeros_on_line</code>, and <code>New.grh</code> already in the RH environment, write kernel proofs for both <code>my_rh : RiemannHypothesis</code> and <code>my_grh_strip : DirichletLZerosOnLine</code>.',
        starter: `theorem my_rh : RiemannHypothesis := ?
theorem my_grh_strip : DirichletLZerosOnLine := ?`,
        check: `#guard my_rh : RiemannHypothesis
#guard my_grh_strip : DirichletLZerosOnLine
#print axioms my_rh`,
        solution: `theorem my_rh : RiemannHypothesis := New.zeta_zeros_on_line New.grh
theorem my_grh_strip : DirichletLZerosOnLine := New.zeros_on_line New.grh`,
        hint: 'Check the types with <code>#check New.zeta_zeros_on_line</code> and <code>#check New.zeros_on_line</code>: both take <code>New.grh : DirichletLNonvanishingRightOfHalf</code>!' } },

      { html: `
<h3>What it actually means to trust a formalised proof</h3>
<p>When a standalone verifier like <a href="https://github.com/leanprover/comparator" target="_blank" rel="noopener">Comparator</a>,
nanoda, or MoonLean gives a thumbs-up to the full 204,583-declaration RH export, zero lines of the
proof body require human peer review. Instead, your entire trust rests on <strong>three small,
auditable things</strong>:</p>
<ol>
<li><strong>The statement definitions (~20 lines + Mathlib imports):</strong> Do <code>Complex</code>,
<code>riemannZeta</code>, and <code>RiemannHypothesis</code> define the mathematical objects we
intend? (A proof where someone redefined <code>riemannZeta s := 1</code> would check—and prove
nothing.)</li>
<li><strong>The axiom footprint (<code>#print axioms</code>):</strong> Does the transitive dependency
cone contain <em>only</em> <code>propext</code>, <code>Classical.choice</code>, and
<code>Quot.sound</code>—with no <code>sorryAx</code> or custom axioms?</li>
<li><strong>The kernel (~4,000 lines of code):</strong> Did independent implementations of
<code>Expr</code>, <code>Level</code>, <code>infer</code>, <code>is_def_eq</code>, inductives, and
quotients accept every declaration?</li>
</ol>` },
      { quiz: {
        q: 'Suppose an AI generates a 500,000-line proof of a Millennium Prize problem using experimental tactics, and two independent Lean kernels accept the export. What must humans still audit?',
        options: [
          'Every tactic call in the 500,000 lines',
          'Only the target theorem statement (and the definitions it mentions) plus that <code>#print axioms</code> lists at most Lean’s three standard axioms',
          'Compiler warnings during elaboration',
          'Nothing at all—any accepted theorem is automatically meaningful'],
        answer: 1,
        explain: 'Independent kernels guarantee the deductive chain from axioms + definitions to the theorem type. Humans only need to verify that the definitions state the right mathematical question and no extra axioms were assumed.' } },
      { html: `
<div class="callout">
<strong>Where to explore next:</strong> Switch to the <strong>Explorer</strong> tab above and toggle
<strong>RH Spine</strong> to search all 15,119 declarations in the Riemann Hypothesis environment
(try <code>riemannZeta</code>, <code>DirichletCharacter</code>, <code>Data</code>, or
<code>star_inequality</code>), or open the <strong>Scratchpad</strong> to build your own inductive
types and proofs on the bare MoonLean kernel.
</div>` },
    ],
  },
];
