import Scholasticism
import Scholasticism.Aquinas.TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns
import Lean

/-! Export constructor fields separately so that a theorem taking one structure
    does not appear to have an empty context. Earlier fields are in scope. -/
open Lean Meta Elab Command

namespace FoundationsRecords

def projectRecord (env : Environment) (n : Name) : Bool :=
  if let some idx := env.getModuleIdxFor? n then
    (`Scholasticism).isPrefixOf env.header.moduleNames[idx.toNat]! && isStructure env n
  else false

run_cmd liftTermElabM do
  let env ← getEnv
  let file ← IO.FS.Handle.mk "output/audit-work/records.jsonl" .write
  let mut count := 0
  for (n, info) in env.constants.toList do
    let .inductInfo i := info | continue
    unless projectRecord env n do continue
    let some (.ctorInfo c) := env.find? i.ctors.head! | throwError "Missing constructor {n}"
    let module := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
    let pos ← findDeclarationRanges? n
    let line := pos.map (·.selectionRange.pos.line) |>.getD 0
    let data ← withNewMCtxDepth do
      forallTelescope c.type fun xs _ => do
        let mut fields := #[]
        for j in [i.numParams:xs.size] do
          let localDecl ← xs[j]!.fvarId!.getDecl
          let ty := localDecl.type
          let nested := ty.getAppFn.constName?.getD .anonymous
          let child := if projectRecord env nested then toString nested else ""
          let kind := if ← isProp ty then "law" else if child.isEmpty then "data" else "record"
          fields := fields.push (toJson #[toString localDecl.userName, kind, (← ppExpr ty).pretty 4096, child])
        return Json.mkObj [("structure", toJson (toString n)), ("module", toJson (toString module)),
                           ("line", toJson line), ("fields", Json.arr fields)]
    file.putStrLn data.compress
    count := count + 1
  file.flush
  logInfo m!"{count} structures inspected."
end FoundationsRecords
