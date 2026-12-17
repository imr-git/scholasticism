import Scholasticism.Suarez.Metaphysics
import Lean

/-! Check the representative connections against the compiled proof terms.
    A module import alone cannot make an application pass this test. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let contents ← IO.FS.readFile "docs/suarez/connections.tsv"
  let rows := (contents.trim.splitOn "\n").drop 1
  let mut checked : List Nat := []
  for row in rows do
    let [dm, _, _, source, application, _] := row.splitOn "\t"
      | throwError "Invalid connection row {row}"
    let some number := dm.toNat? | throwError "Invalid disputation number {dm}"
    let some (.thmInfo proof) := env.find? application.toName
      | throwError "Application is missing or is not a theorem: {application}"
    unless proof.value.getUsedConstants.contains source.toName do
      throwError "The proof of {application} does not apply {source}"
    checked := number :: checked
  unless checked.reverse == (List.range 54).map Nat.succ do
    throwError "Expected one representative proof per disputation in edition order"
  logInfo "Verified 54 source-to-application links in compiled Lean proofs."
