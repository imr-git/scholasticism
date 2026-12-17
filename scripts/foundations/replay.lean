import Scholasticism
import Scholasticism.Aquinas.TheSourcesOfSacredTeachingAndTheUseOfScripturalSigns
import Mathlib.Data.Fintype.Basic
import Lean

/-! Like scripts/replay_suarez_finite_models.lean, this instantiates the
    compiled declaration, independently of the formula translator and Z3.
    Use the original binder position, since arrows can have repeated names. -/
open Lean Meta Elab Command
namespace FoundationsReplay
set_option maxHeartbeats 0
set_option maxRecDepth 8000

local instance propEq (p q : Prop) [Decidable p] [Decidable q] : Decidable (p = q) :=
  if t : p ↔ q then isTrue (propext t) else isFalse (fun e => t (iff_of_eq e))

local instance propAll (p : Prop → Prop) [Decidable (p True)] [Decidable (p False)] :
    Decidable (∀ a, p a) :=
  if t : p True ∧ p False then isTrue (by
    intro a
    by_cases h : a
    · exact (propext (iff_true_intro h)).symm ▸ t.1
    · exact (propext (iff_false_intro h)).symm ▸ t.2)
  else isFalse (fun h => t ⟨h True,h False⟩)

private def cell (values : List Nat) (i : Nat) : Nat := values.getD i 0
private abbrev holds (values : List Nat) (i : Nat) : Prop := cell values i = 1
private def element (k : Nat) (values : List Nat) (i : Nat) : Fin (k+1) :=
  ⟨cell values i % (k+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

private partial def interpret (ty : Expr) (size : Nat) (values : Expr) (index : Expr) : MetaM Expr := do
  if ty.isProp then return mkApp2 (mkConst ``holds) values index
  if let .forallE n dom body bi := ty then
    unless ← isDefEq dom (mkApp (mkConst ``Fin) (mkNatLit size)) do
      throwError "Unsupported input {dom}"
    return ← withLocalDecl n bi dom fun a => do
      let idx := mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.mul) index (mkNatLit size))
        (mkApp2 (mkConst ``Fin.val) (mkNatLit size) a)
      mkLambdaFVars #[a] (← interpret (body.instantiate1 a) size values idx)
  return mkApp3 (mkConst ``element) (mkNatLit (size-1)) values index

private partial def decideParts (p : Expr) : MetaM Expr := do
  try
    withTransparency .all (mkDecideProof p)
  catch ex =>
    -- Splitting large conjunctions avoids constructing one very large
    -- Decidable instance for all hypotheses at once.
    if p.isAppOfArity ``And 2 then
      let a ← decideParts p.appFn!.appArg!
      let b ← decideParts p.appArg!
      mkAppM ``And.intro #[a,b]
    else if p.isAppOfArity ``Not 1 && p.appArg!.isAppOfArity ``And 2 then
      let pair := p.appArg!
      for (side, proj) in [(pair.appFn!.appArg!, ``And.left), (pair.appArg!, ``And.right)] do
        try
          let counter ← decideParts (mkNot side)
          return ← withLocalDeclD `h pair fun h => do
            mkLambdaFVars #[h] (mkApp counter (← mkAppM proj #[h]))
        catch _ => continue
      throw ex
    else if p.isAppOfArity ``Not 1 && p.appArg!.isForall then
      -- Refute a long universal by exhibiting a particular false instance.
      let t := p.appArg!
      let dom := t.bindingDomain!
      unless dom.isAppOfArity ``Fin 1 do throw ex
      let some size ← getNatValue? dom.appArg! | throw ex
      for i in [:size] do
        let x := mkApp3 (mkConst ``element) (mkNatLit (size-1)) (toExpr [i]) (mkNatLit 0)
        try
          let counter ← decideParts (mkNot (t.bindingBody!.instantiate1 x))
          return ← withLocalDeclD `h t fun h => mkLambdaFVars #[h] (mkApp counter (mkApp h x))
        catch _ => continue
      throw ex
    else throw ex

private def verify (nm : String) (omitIdx size : Nat) (tables : Json) : MetaM Unit := do
  let ci ← getConstInfo nm.toName
  let mut t := ci.type.instantiateLevelParams ci.levelParams (List.replicate ci.levelParams.length .zero)
  let mut i := 0
  let mut signed := #[]
  let mut skipped := false
  while t.isForall do
    let .forallE _ ty body _ := t | unreachable!
    if ← isProp ty then
      if body.hasLooseBVar 0 then throwError "Dependent proof binder"
      signed := signed.push (if i == omitIdx then mkNot ty else ty)
      if i == omitIdx then skipped := true
      t := body.instantiate1 (mkConst ``True.intro)
    else
      let term ← if ty.isSort && !ty.isProp then
          pure (mkApp (mkConst ``Fin) (mkNatLit size))
        else do
          let .ok cells := tables.getObjValAs? (List Nat) s!"v{i}" | throwError "Missing symbol {i}"
          interpret ty size (toExpr cells) (mkNatLit 0)
      unless ← isDefEq (← inferType term) ty do throwError "Domain mismatch"
      t := body.instantiate1 term
    i := i+1
  unless skipped do throwError "Unknown premise {omitIdx}"
  let mut result := mkNot t
  for prop in signed.reverse do result := mkAnd prop result
  let cert ← instantiateMVars (← decideParts result)
  if cert.hasMVar || cert.hasFVar || cert.hasSorry then throwError "Unfinished proof"
  let decl := Declaration.thmDecl { name := `FoundationsReplay.certificate, levelParams := [],
                                    type := result, value := cert }
  unless ((← getEnv).addDeclCore 0 decl).isOk do throwError "Kernel rejection"

run_cmd liftTermElabM do
  let some part ← IO.getEnv "SCHOLASTIC_AUDIT_PART" | throwError "Run replay.py"
  let data ← IO.FS.readFile s!"output/audit-work/models{part}.jsonl"
  let failed ← IO.FS.Handle.mk s!"output/audit-work/failed{part}.txt" .write
  let mut checked := 0
  let mut errors := 0
  -- Each proof is closed. Releasing the accumulated metavariable state
  -- keeps later checks independent of the number of preceding trials.
  let base ← saveState
  let mut nextReset := 100
  let mut nextUpdate := 1000
  for line in data.trim.splitOn "\n" do
    if checked >= nextReset then
      base.restore
      nextReset := checked + 100
      failed.flush
    if checked >= nextUpdate then
      IO.FS.writeFile s!"output/audit-work/progress{part}.txt" s!"{checked}\n"
      nextUpdate := nextUpdate + 1000
    let .ok (.arr row) := Json.parse line | throwError "Invalid row"
    let .ok nm := row[0]!.getStr? | throwError "Invalid name"
    let .ok trials := row[1]!.getArr? | throwError "Invalid trials"
    for trial in trials do
      let .ok model := trial.getArr? | throwError "Invalid trial"
      let .ok i := model[0]!.getNat? | throwError "Invalid index"
      let .ok size := model[1]!.getNat? | throwError "Invalid size"
      try
        withNewMCtxDepth (verify nm i size model[2]!)
        checked := checked + 1
      catch e =>
        errors := errors + 1
        let message := (← e.toMessageData.toString).take 240
        failed.putStrLn s!"{nm} {i} {message}"
        if errors > 100 then throwError "Too many invalid witnesses: {message}"
  failed.flush
  IO.FS.writeFile s!"output/audit-work/progress{part}.txt" s!"{checked}\n"
  IO.println s!"Kernel checked {checked} witnesses, {errors} failed."
  if errors != 0 then throwError "Certificate verification failed."
end FoundationsReplay
