inductive Tree where
  | node : List Tree → Tree

mutual
  def Tree.size : Tree → Nat
    | .node ts => Tree.sizeList ts + 1
  def Tree.sizeList : List Tree → Nat
    | [] => 0
    | t :: ts => t.size + Tree.sizeList ts
end

theorem treeSize : (Tree.node [.node [], .node [.node []]]).size = 4 := by decide

-- Nested through Array, which itself contains a List: two auxiliary types.
inductive Rose (α : Type u) where
  | mk : α → Array (Rose α) → Rose α

-- Nested through types with several parameters, inside a mutual block.
mutual
  inductive Expr' where
    | lit : Nat → Expr'
    | pair : Option (Expr' × Stmt) → Expr'
  inductive Stmt where
    | seq : List Stmt → Stmt
    | eval : Expr' → Stmt
end

noncomputable def roseRec := @Rose.rec
noncomputable def exprRec := @Expr'.rec
noncomputable def syntaxRec := @Lean.Syntax.rec

-- Used by the tests, which rename Two.a in the export.
inductive Two (α : Type) where
  | a : Two α
  | b : Two α

inductive UsesTwo where
  | mk : Two UsesTwo → UsesTwo
