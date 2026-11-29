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

///|
test "streamed exports load into their own environment" {
  @playground.reset(360)
  @playground.select("rh") |> ignore
  @playground.stream_begin("lem\n")
  let ndjson =
    #|{"in":1,"str":{"pre":0,"str":"P"}}
    #|{"in":2,"str":{"pre":0,"str":"lem"}}
    #|{"ie":0,"sort":0}
    #|{"const":{"name":1,"us":[]},"ie":1}
    #|{"axiom":{"isUnsafe":false,"levelParams":[],"name":1,"type":0}}
    #|{"axiom":{"isUnsafe":false,"levelParams":[],"name":2,"type":1}}
  inspect(@playground.stream_feed(ndjson[:50].to_owned()), content="")
  inspect(@playground.stream_feed(ndjson[50:].to_owned()), content="")
  let end_str = @playground.stream_end()
  inspect(end_str.contains("\"added\":2"), content="true")
  inspect(end_str.contains("\"errors\":[]"), content="true")
  let out = @playground.run("theorem t : P := lem\n#print axioms t")
  inspect(
    out.contains("depends on axioms: [P]\\nand on 1 theorems"),
    content="true",
  )
  inspect(@playground.select("main"), content="0")
  inspect(
    @playground.run("#check P").contains("unknown identifier"),
    content="true",
  )
  inspect(@playground.select("rh"), content="2")
}

///|
test "anatomy reports hash-consed DAG stats and dependencies" {
  @playground.reset(360)
  let out = @playground.run(
    (
      #|axiom P : Prop
      #|theorem lem : P → P := fun (h : P) => h
      #|theorem dup : P → P := fun (h : P) => lem (lem h)
      #|#anatomy dup
    ),
  )
  inspect(out.contains("\\\"kind\\\":\\\"anatomy\\\"") || out.contains("\"anatomy\""), content="true")
  inspect(out.contains("dup"), content="true")
  inspect(out.contains("lem"), content="true")
}

