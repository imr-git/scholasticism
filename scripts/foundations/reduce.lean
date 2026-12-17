import Scholasticism
import Scholasticism.Aquinas.TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns
import Aesop
import Lean

/-! Attempt a *joint* strengthening for each theorem. The proof search runs
    after rebuilding the closed theorem type, outside the original local
    context. Only a successful kernel check can add a line to the output. -/
open Lean Elab Tactic Meta Command
namespace ReductionAudit
set_option maxHeartbeats 0
set_option maxRecDepth 8000

def validate (v : TheoremVal) (skip : List Nat) : TermElabM Bool := do
  let ty ← forallTelescope v.type fun xs conclusion => do
    let keep := (xs.zip (Array.range xs.size)).filterMap (fun (x,i) => if skip.contains i then none else some x)
    mkForallFVars keep conclusion
  if ty.hasFVar then return false
  let start ← saveState
  try
    let goal ← mkFreshExprSyntheticOpaqueMVar ty
    let (remaining, _) ← Aesop.search goal.mvarId! (options := {
      maxRuleApplications := 80, maxRuleApplicationDepth := 15, terminal := true })
    unless remaining.isEmpty do return false
    let proof ← instantiateMVars goal
    if proof.hasMVar || proof.hasSorry || proof.hasFVar then return false
    let n := `ReductionAudit.candidate
    let decl : TheoremVal := { v with name := n, type := ty, value := proof }
    match (← getEnv).addDeclCore 0 (.thmDecl decl) with
    | .error _ => return false
    | .ok env =>
      let (_, state) := ((CollectAxioms.collect n).run env).run {}
      return state.axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a)
  catch _ => return false
  finally start.restore

run_cmd liftTermElabM do
  let part := (← IO.getEnv "SCHOLASTIC_AUDIT_PART").getD ""
  let data ← IO.FS.readFile s!"output/audit-work/candidates{part}.tsv"
  let out ← IO.FS.Handle.mk s!"output/audit-work/reductions{part}.tsv" .write
  let env ← getEnv
  let mut count := 0
  let mut solved := 0
  for row in data.trim.splitOn "\n" do
    let [nm, positions] := row.splitOn "\t" | throwError "Bad request {row}"
    let some (.thmInfo v) := env.find? nm.toName | throwError "Cannot find {nm}"
    let ids := (positions.splitOn ",").map (·.toNat!)
    let mut reduced := []
    if ← validate v ids then
      reduced := ids
    else if ids.length > 1 then
      for i in ids do
        if ← validate v (reduced ++ [i]) then reduced := reduced ++ [i]
    if !reduced.isEmpty then
      out.putStrLn (nm ++ "\t" ++ String.intercalate "," (reduced.map toString))
      solved := solved + reduced.length
    count := count + 1
    if count % 50 == 0 then out.flush
  out.flush
  logInfo m!"{solved} redundant inputs across {count} candidate statements examined."
end ReductionAudit
