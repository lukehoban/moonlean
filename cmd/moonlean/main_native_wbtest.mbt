///|
test "-j workers' summaries are merged" {
  let w1 = Summary::new()
  w1.total = 10
  let t = @kernel.Decl::Single({
    name: "T",
    level_params: [],
    ty: @kernel.sort(Zero),
    kind: Axiom,
  })
  w1.fail(4, t, "T: bad") |> ignore
  // An unsupported declaration is seen by every worker, but the first one
  // reports it.
  w1.skip({ line: 2, name: "S", constants: ["S"], reason: "unsafe", })
  let w2 = Summary::new()
  w2.skip(
    { line: 2, name: "S", constants: ["S"], reason: "unsafe", },
    reported=false,
  )
  w2.total = 10
  w2.fail(4, t, "T: bad", reported=false) |> ignore
  w2.fail(
    7,
    Single({ name: "u", level_params: [], ty: @kernel.sort(Zero), kind: Axiom, }),
    "u: unknown constant T",
  )
  |> ignore
  let s = Summary::new()
  let last = []
  for line in [..w2.shard_lines(), ..w1.shard_lines(), "✓ x"] {
    last.push(s.merge_line(line))
  }
  assert_eq(last, [
    Some(false),
    Some(true),
    Some(false),
    Some(false),
    Some(true),
    None,
  ])
  assert_eq(s.lines(), [
    "root cause: T (1 cascade)", "skipped: S", "checked 8 declarations, 2 failed (1 root cause, 1 cascade), 1 skipped (unsupported)",
  ])
}
