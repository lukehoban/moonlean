///|
test "print axioms follows dependencies" {
  @playground.reset(360)
  let out = @playground.run(
    (
      #|axiom P : Prop
      #|axiom rh : P
      #|theorem t : P := rh
      #|def u : Prop → Prop := fun (a : Prop) => a
      #|#print axioms t
      #|#print axioms u
    ),
  )
  inspect(
    out.contains("'t' depends on axioms: [rh, P]") ||
    out.contains("'t' depends on axioms: [P, rh]"),
    content="true",
  )
  inspect(out.contains("'u' does not depend on any axioms"), content="true")
}
