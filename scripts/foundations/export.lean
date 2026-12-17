import Scholasticism
import Scholasticism.Aquinas.TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns
import Lean

/-! Run with lake env lean scripts/foundations/export.lean.
    Export kernel terms from the imported project, including intermediate definitions.
    A discarded environment checks the simultaneous deletion of vacant proof binders. -/
open Lean Meta Elab Command

namespace FoundationsAudit
set_option maxHeartbeats 0
set_option maxRecDepth 8000

def render (t : Expr) : MetaM String := do
  return (← ppExpr t).pretty 4096

def projName (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => (`Scholasticism).isPrefixOf env.header.moduleNames[i.toNat]!

def constants (env : Environment) (e : Expr) : Array String :=
  ((e.getUsedConstants.filter (projName env)).qsort Name.lt).map toString

/-- A small syntax for the independent finite-model checker. Preserve de Bruijn
    indices and parameter positions. No unfolding or guessed logical operators. -/
partial def syntaxTree (xs : Array Expr) (e : Expr) : Json :=
  let node (s : String) (es : Array Expr) := Json.arr (#[toJson s] ++ es.map (syntaxTree xs))
  let e := e.consumeMData
  match e with
  | .sort .zero => toJson "Prop"
  | .sort (.succ _) => toJson "Type"
  | .bvar i => toJson s!"b{i}"
  | .fvar id => toJson s!"v{(xs.findIdx? (·.fvarId! == id)).get!}"
  | .forallE _ t b _ => node "all" #[t,b]
  | .lam _ t b _ => node "lam" #[t,b]
  | .const n _ => toJson (toString n)
  | .app .. =>
    match e.getAppFn.consumeMData with
    | .const n _ => node (toString n) e.getAppArgs
    | .fvar id => node s!"v{(xs.findIdx? (·.fvarId! == id)).get!}" e.getAppArgs
    | _ => Json.null
  | _ => Json.null

def statement (env : Environment) (v : TheoremVal) : MetaM Json :=
  forallTelescope v.type fun xs conclusion => do
    let trees ← xs.mapM fun x => do pure (syntaxTree xs (← x.fvarId!.getDecl).type)
    let proof := v.value.beta xs
    let mut keep := #[]
    let mut fields := #[]
    let mut needed := #[conclusion, proof]
    for x in xs.reverse do
      let l ← x.fvarId!.getDecl
      let prop ← isProp l.type
      let used := needed.any (fun t => t.containsFVar x.fvarId!)
      let head := l.type.getAppFn.constName?.getD .anonymous
      let pack := projName env head && isStructure env head
      let role := if prop then "premise" else if pack then "record" else if l.binderInfo.isInstImplicit then "instance" else "parameter"
      if !prop || used then
        keep := keep.push x
        needed := needed.push l.type
      fields := fields.push (toJson #[toString l.userName, role, ← render l.type,
        if prop && !used then "drop" else "", if pack then toString head else ""])
    keep := keep.reverse
    if keep.size < xs.size then
      let reduced : TheoremVal := { v with
        name := `FoundationsAudit.candidate
        type := ← mkForallFVars keep conclusion, value := ← mkLambdaFVars keep proof }
      match env.addDeclCore 0 (.thmDecl reduced) with
      | .ok _ => pure ()
      | .error _ => throwError "Kernel rejected reduction: {v.name}"
    return Json.mkObj [("trees", Json.arr (trees.push (syntaxTree xs conclusion))), ("args", toJson fields.reverse), ("goal", toJson (← render conclusion))]

def exportAll : MetaM Unit := do
  let env ← getEnv
  let h ← IO.FS.Handle.mk "output/audit-work/lean.jsonl" .write
  let mut count := 0
  let mut proofs := 0
  for (n, info) in env.constants.toList do
    unless projName env n do continue
    let mod := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
    let pos ← findDeclarationRanges? n
    let line := pos.map (·.selectionRange.pos.line) |>.getD 0
    let value := info.value?
    let kind := match info with
      | .thmInfo _ => "proof"
      | .inductInfo _ => if isStructure env n then "structure" else "inductive"
      | .defnInfo _ => "definition"
      | .axiomInfo _ => "axiom"
      | _ => "other"
    let mut extra := Json.null
    let mut axioms := #[]
    if let .thmInfo v := info then
      if line > 0 && (!n.isInternal || isPrivateName n) then
        extra ← withNewMCtxDepth (statement env v)
        let (_, state) := ((CollectAxioms.collect n).run env).run {}
        axioms := (state.axioms.qsort Name.lt).map toString
        for a in state.axioms do
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
            throwError "Extra axiom: {n} depends on {a}"
        proofs := proofs + 1
    let row := Json.mkObj [("name", toJson (toString n)), ("module", toJson (toString mod)),
      ("line", toJson line), ("kind", toJson kind), ("statement", extra), ("axioms", toJson axioms),
      ("type", toJson (constants env info.type)),
      ("body", toJson ((value.map (constants env)).getD #[]))]
    h.putStrLn row.compress
    count := count + 1
    if count % 5000 == 0 then h.flush
  h.flush
  logInfo m!"{count} project constants and {proofs} source proofs audited."

run_cmd liftTermElabM do exportAll
end FoundationsAudit
