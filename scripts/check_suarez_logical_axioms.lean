import Scholasticism.Suarez.Metaphysics
import Lean.Elab.Print

/-! Run from the repository root. Use the transitive collector behind `#print axioms`
    on the original, universally quantified theorem of each source section. -/
open Lean Elab Command

run_cmd do
  let catalogue ← IO.FS.readFile "docs/suarez/sections.tsv"
  let mut distribution : List (String × Nat) := []
  let mut total := 0
  for row in (catalogue.trim.splitOn "\n").drop 1 do
    let [_, _, _, _, _, name, _, _] := row.splitOn "\t" | throwError "Malformed catalogue row"
    let env ← getEnv
    unless env.contains name.toName do throwError "Missing theorem {name}"
    let (_, state) := ((CollectAxioms.collect name.toName).run env).run {}
    let axioms := (state.axioms.qsort Name.lt).toList
    for a in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Additional axiom {a} in {name}"
    let key := toString axioms
    let count := (distribution.lookup key).getD 0
    distribution := (key, count + 1) :: distribution.filter (fun entry => entry.1 != key)
    total := total + 1
  unless total == 328 do throwError "Expected 328 section declarations, found {total}"
  for (axioms, count) in distribution do
    logInfo m!"{count} declarations depend on {axioms}"
