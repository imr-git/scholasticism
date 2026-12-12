import Scholasticism.Suarez.Metaphysics
import Mathlib.Data.Fintype.Basic
import Lean

/-! Kernel verification of finite countermodels instantiated in the original section types.
Set SUAREZ_FINITE_CERTIFICATES to the solver's JSONL certificate file. -/

open Lean Meta Elab Command

namespace Suarez.FiniteReplay

private def valueAt (cells : List (Nat × Nat)) (index : Nat) : Nat :=
  ((cells.find? fun p => p.1 == index).map Prod.snd).getD 0

private abbrev holdsAt (cells : List (Nat × Nat)) (index : Nat) : Prop :=
  valueAt cells index = 1

private def elementAt (widthMinusOne : Nat) (cells : List (Nat × Nat)) (index : Nat) :
    Fin (widthMinusOne + 1) :=
  ⟨valueAt cells index % (widthMinusOne + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

private def jsonField {α} [FromJson α] (j : Json) (field : String) : MetaM α := do
  match j.getObjValAs? α field with
  | .ok v => return v
  | .error msg => throwError "Invalid field {field}: {msg}"

private def cellsFor (model : Json) (name : String) : MetaM (List (Nat × Nat)) := do
  let fields : Json ← jsonField model "nonzero"
  match fields.getObjVal? name with
  | .error _ => return []
  | .ok val =>
    let .ok entries := fromJson? (α := Array (Array Nat)) val | throwError "Invalid cells for {name}"
    entries.toList.mapM fun pair => do
      unless pair.size == 2 do throwError "Invalid cell for {name}"
      return (pair[0]!,pair[1]!)

private def finWidth (t : Expr) : MetaM Nat := do
  let t ← whnf t
  unless t.isAppOfArity ``Fin 1 do throwError "Expected a finite sort, got {← ppExpr t}"
  let some n ← getNatValue? t.appArg! | throwError "Symbolic domain size"
  if n == 0 then throwError "Empty certificate domain"
  return n

private partial def tableFn (ty : Expr) (cells : List (Nat × Nat)) (index : Expr) : MetaM Expr := do
  let ty ← whnf ty
  if ty.isProp then return mkApp2 (mkConst ``holdsAt) (toExpr cells) index
  if let .forallE n dom body bi := ty then
    let width ← finWidth dom
    return ← withLocalDecl n bi dom fun a => do
      let idx := mkApp2 (mkConst ``Nat.add) (mkApp2 (mkConst ``Nat.mul) index (mkNatLit width))
        (mkApp2 (mkConst ``Fin.val) (mkNatLit width) a)
      let result ← tableFn (body.instantiate1 a) cells idx
      mkLambdaFVars #[a] result
  let width ← finWidth ty
  return mkApp3 (mkConst ``elementAt) (mkNatLit (width - 1)) (toExpr cells) index

private def symbolTerm (model : Json) (name : String) (t : Expr) : MetaM Expr := do
  tableFn t (← cellsFor model name) (mkNatLit 0)

-- The input type of the first declaration is a data-only record. Use its actual constructor.
private def scopeStructure (model : Json) (t : Expr) : MetaM Expr := do
  let topic := t.appArg!
  let ty ← mkArrow topic (mkSort .zero)
  let mut fields := #[topic]
  let mut i := 1
  for n in ["direct","realBeing","beingOfReason","mereAggregate","substance","immaterial","inCategory"] do
    fields := fields.push (← symbolTerm model s!"f{i}_{n}" ty)
    i := i + 1
  fields := fields.push (← symbolTerm model "f8_god" topic)
  return mkAppN (mkConst ``SubjectMatter.mk [.zero]) fields

private abbrev evidenceClauses {α : Type u} (s : SubjectMatter α) : Prop :=
  s.direct s.god ∧ s.substance s.god ∧ ¬ s.inCategory s.god ∧
    (∃ x, s.direct x ∧ ¬ s.substance x) ∧ (∃ x, s.beingOfReason x ∧ ¬ s.direct x) ∧
    (∃ x, s.mereAggregate x ∧ ¬ s.direct x)

private theorem evidenceIff {α : Type u} (s : SubjectMatter α) : ScopeEvidence s ↔ evidenceClauses s := by
  constructor <;> rintro ⟨a,b,c,d,e,f⟩ <;> exact ⟨a,b,c,d,e,f⟩

private abbrev candidateClauses (p : Proposal → Prop) : Prop :=
  p .includingBeingsOfReason ∨ p .includingMereAggregates ∨ p .godAlone ∨
  p .immaterialSubstance ∨ p .categorizedBeing ∨ p .substance ∨ p .realBeing

private theorem proposalsIff (p : Proposal → Prop) : (∃ x, p x) ↔ candidateClauses p := by
  constructor
  · rintro ⟨x,h⟩
    cases x <;> simp [candidateClauses, h]
  · rintro (h|h|h|h|h|h|h)
    · exact ⟨.includingBeingsOfReason,h⟩
    · exact ⟨.includingMereAggregates,h⟩
    · exact ⟨.godAlone,h⟩
    · exact ⟨.immaterialSubstance,h⟩
    · exact ⟨.categorizedBeing,h⟩
    · exact ⟨.substance,h⟩
    · exact ⟨.realBeing,h⟩

private def proveClosed (p : Expr) : MetaM Expr := do
  let normalized ← deltaExpand p fun n =>
    n == ``Adequate || n == ``candidateClauses || (``SubjectMatter.covers).isPrefixOf n
  withTransparency .all (mkDecideProof normalized)

private def signedProof (p : Expr) (positive : Bool) : MetaM Expr := do
  let signed := if positive then p else mkNot p
  let mut eqv : Option Expr := none
  if p.isAppOf ``ScopeEvidence then
    eqv := some (← mkAppM ``evidenceIff #[p.appArg!])
  if p.isAppOfArity ``Exists 2 && p.appFn!.appArg!.isConstOf ``Proposal then
    eqv := some (← mkAppM ``proposalsIff #[p.appArg!])
  if let some h := eqv then
    let normalized := (← inferType h).appArg!
    if positive then
      return ← mkAppM ``Iff.mpr #[h, ← proveClosed normalized]
    else
      let negEquiv ← mkAppM ``not_congr #[h]
      return ← mkAppM ``Iff.mpr #[negEquiv, ← proveClosed (mkNot normalized)]
  proveClosed signed

private def collect {m : Type → Type} [Monad m] (xs : Array Expr) (f : Expr → Expr → m Expr) :
    m Expr := do
  let mut acc := xs[xs.size-1]!
  for x in xs.pop.reverse do acc ← f x acc
  return acc

private def interpret (name : String) (model sizes : Json) :
    MetaM (Array (String × Expr) × Expr) := do
  let ci ← getConstInfo name.toName
  let mut cur := ci.type.instantiateLevelParams ci.levelParams (List.replicate ci.levelParams.length .zero)
  let mut index := 0
  let mut premises := #[]
  while cur.isForall do
    let .forallE n ty body _ := cur | unreachable!
    if ← isProp ty then
      if body.hasLooseBVar 0 then throwError "Proof-dependent result"
      premises := premises.push (n.toString,ty)
      cur := body.instantiate1 (mkConst ``True.intro)
    else
      let mut term := ty
      if ty.isSort && !ty.isProp then
        let size : Nat ← jsonField sizes s!"S{index}_{n}"
        term := mkApp (mkConst ``Fin) (mkNatLit size)
      else if ty.isAppOf ``SubjectMatter then
        term ← scopeStructure model ty
      else
        term ← symbolTerm model s!"f{index}_{n}" ty
      unless ← isDefEq (← inferType term) ty do throwError "Ill-typed interpretation for {n}"
      cur := body.instantiate1 term
    index := index + 1
  return (premises, cur)

private def checkRow (r : Json) (id : Nat) : MetaM Unit := do
  let name : String ← jsonField r "theorem"
  let localName : String ← jsonField r "premise"
  let model : Json ← jsonField r "model"
  let sizes : Json ← jsonField model "sizes"
  let (inputs, goalType) ← interpret name model sizes
  let mut signed : Array (Expr × Bool) := #[]
  if let .ok oldNameJson := r.getObjVal? "original_theorem" then
    let .ok oldName := fromJson? (α := String) oldNameJson | throwError "Invalid original theorem"
    let (before, oldConclusion) ← interpret oldName model sizes
    unless ← isDefEq goalType oldConclusion do throwError "Refinement changed the conclusion"
    let selected := before.filter (fun h => h.1 == localName)
    unless selected.size == 1 do throwError "Missing or ambiguous original premise {localName}"
    for (_, ty) in inputs do signed := signed.push (ty, true)
    signed := signed.push (selected[0]!.2, false)
  else
    unless (inputs.filter (fun h => h.1 == localName)).size == 1 do
      throwError "Missing or ambiguous omitted input {localName}"
    for (n, ty) in inputs do signed := signed.push (ty, n != localName)
    signed := signed.push (goalType, false)
  let signs := signed.map (fun (ty, positive) => if positive then ty else mkNot ty)
  let proofs ← signed.mapM (fun (ty, positive) => signedProof ty positive)
  let goal ← collect signs (fun a b => pure (mkAnd a b))
  let proof ← collect proofs (fun a b => mkAppM ``And.intro #[a,b])
  let checked ← instantiateMVars proof
  if checked.hasMVar || checked.hasSorry || checked.hasFVar then throwError "Open or incomplete certificate"
  addDecl (.thmDecl {name := .str `Suarez.FiniteReplay s!"certificate{id}", levelParams := [], type := goal, value := checked})

run_cmd liftTermElabM do
  let path ← IO.getEnv "SUAREZ_FINITE_CERTIFICATES"
  let text ← IO.FS.readFile (path.getD "docs/suarez/finite-model-results.jsonl")
  let mut i := 0
  for line in text.trim.splitOn "\n" do
    let .ok row := Json.parse line | throwError "Malformed JSONL"
    let status : String ← jsonField row "status"
    if status == "countermodel" then
      try withCurrHeartbeats <| checkRow row i catch ex =>
        let sec : String ← jsonField row "section"
        let pn : String ← jsonField row "premise"
        throwError "Countermodel {i}: {sec} / {pn}: {← ex.toMessageData.toString}"
      i := i+1
  IO.println s!"Kernel-checked {i} countermodels against the specified Lean declarations."

end Suarez.FiniteReplay
