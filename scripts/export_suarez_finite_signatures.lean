import Scholasticism.Suarez.Metaphysics
import Lean

/-! Export the original declaration of each section to a many-sorted first-order syntax.
Run from the repository root with lake env lean scripts/export_suarez_finite_signatures.lean.
Functions, predicates and object constants keep one interpretation throughout a section.
An unsupported type or connective skips the entire section. -/

open Lean Meta Elab Command

namespace Suarez.FiniteSignatures

/-! Two canonical sections quantify over records. These equivalences preserve the
individual premises and the allowed interpretations when records are represented by fields. -/
open Suarez

private def evidenceFormula {α : Type u} (s : SubjectMatter α) : Prop :=
  s.direct s.god ∧ s.substance s.god ∧ ¬ s.inCategory s.god ∧
  (∃ x, s.direct x ∧ ¬ s.substance x) ∧
  (∃ x, s.beingOfReason x ∧ ¬ s.direct x) ∧ (∃ x, s.mereAggregate x ∧ ¬ s.direct x)

private theorem evidenceExact {α : Type u} (s : SubjectMatter α) :
    ScopeEvidence s ↔ evidenceFormula s := by
  constructor
  · rintro ⟨g, sub, cat, accident, reason, heap⟩
    exact ⟨g, sub, cat, accident, reason, heap⟩
  · rintro ⟨g, sub, cat, accident, reason, heap⟩
    exact ⟨g, sub, cat, accident, reason, heap⟩

private def catalogueFormula {α : Type u} (s : SubjectMatter α) : Prop :=
  let adequate := fun p => Adequate s.direct (s.covers p)
  adequate .includingBeingsOfReason ∨ adequate .includingMereAggregates ∨
  adequate .godAlone ∨ adequate .immaterialSubstance ∨ adequate .categorizedBeing ∨
  adequate .substance ∨ adequate .realBeing

private theorem catalogueExact {α : Type u} (s : SubjectMatter α) :
    (∃ p, Adequate s.direct (s.covers p)) ↔ catalogueFormula s := by
  constructor
  · rintro ⟨p, h⟩
    cases p <;> simp [catalogueFormula, h]
  · intro h
    rcases h with h | h | h | h | h | h | h
    · exact ⟨.includingBeingsOfReason, h⟩
    · exact ⟨.includingMereAggregates, h⟩
    · exact ⟨.godAlone, h⟩
    · exact ⟨.immaterialSubstance, h⟩
    · exact ⟨.categorizedBeing, h⟩
    · exact ⟨.substance, h⟩
    · exact ⟨.realBeing, h⟩

private theorem scopeSignature {Topic : Type u}
    (direct realBeing beingOfReason mereAggregate substance immaterial inCategory : Topic → Prop)
    (god : Topic)
    (e : evidenceFormula ⟨direct, realBeing, beingOfReason, mereAggregate, substance, immaterial, inCategory, god⟩)
    (catalogue : catalogueFormula ⟨direct, realBeing, beingOfReason, mereAggregate, substance, immaterial, inCategory, god⟩) :
    Adequate direct realBeing :=
  real_being_adequate ((evidenceExact _).mpr e) ((catalogueExact _).mpr catalogue)

private def senses {Topic : Type u} (essence rawActual : Topic → Prop) : SensesOfBeing Topic :=
  ⟨essence, fun x => rawActual x ∧ essence x, fun _ h => h.2⟩

/-- Conversely every admissible record occurs in this parametrization. -/
private theorem sensesExact {Topic : Type u} (b : SensesOfBeing Topic) :
    senses b.hasRealEssence b.actuallyExists = b := by
  cases b with
  | mk possible actual admissible =>
    have equality : (fun x => actual x ∧ possible x) = actual :=
      funext fun x => propext ⟨And.left, fun h => ⟨h, admissible x h⟩⟩
    simp [senses, equality]

private theorem actualitySignature {Topic : Type u} (essence rawActual : Topic → Prop) (x : Topic) :
    essence x ↔ (rawActual x ∧ essence x) ∨ (essence x ∧ ¬ (rawActual x ∧ essence x)) :=
  actual_or_potential (senses essence rawActual) x

structure Symbol where
  name : String
  args : Array String
  result : String
  deriving ToJson

private structure Signature where
  sorts : List (FVarId × String) := []
  syms : List (FVarId × Symbol) := []

private abbrev Bound := List (FVarId × String × String)

private def node (tag : String) (args : Array Json := #[]) : Json :=
  Json.arr (#[toJson tag] ++ args)

private def sortName (s : Signature) (e : Expr) : MetaM String := do
  let t ← whnf e
  if t.isProp then return "Prop"
  if let .fvar id := t then
    if let some n := s.sorts.lookup id then return n
  throwError "unsupported sort: {← ppExpr e}"

private partial def arrowSig (s : Signature) (e : Expr)
    (args : Array String := #[]) : MetaM (Array String × String) := do
  let t ← whnf e
  if let .forallE _ dom body _ := t then
    if body.hasLooseBVars then throwError "dependent symbol type: {← ppExpr e}"
    let a ← sortName s dom
    if a == "Prop" then throwError "symbol takes a proposition as an argument: {← ppExpr e}"
    return ← arrowSig s body (args.push a)
  return (args, ← sortName s t)

private partial def encode (s : Signature) (bound : Bound) (e : Expr) (expect : String) :
    MetaM Json := do
  let t := e.consumeMData.headBeta
  let funExpr := t.getAppFn
  let args := t.getAppArgs
  if let .fvar id := funExpr then
    if let some (varName, varSort) := bound.lookup id then
      unless args.isEmpty && expect == varSort do throwError "higher-order or ill-sorted bound variable"
      return node "var" #[toJson varName]
    if let some sym := s.syms.lookup id then
      unless args.size == sym.args.size && expect == sym.result do
        throwError "partial or ill-sorted application of {sym.name}"
      let mut xs := #[toJson sym.name]
      for (arg, sort) in args.zip sym.args do
        xs := xs.push (← encode s bound arg sort)
      return node "app" xs
    throwError "unrepresented free variable: {← ppExpr t}"
  if expect == "Prop" then
    if t.isConstOf ``True then return node "true"
    if t.isConstOf ``False then return node "false"
    if t.isAppOfArity ``Not 1 then return node "not" #[← encode s bound args[0]! "Prop"]
    for (name, tag) in [(``And, "and"), (``Or, "or"), (``Iff, "iff")] do
      if t.isAppOfArity name 2 then
        return node tag #[← encode s bound args[0]! "Prop", ← encode s bound args[1]! "Prop"]
    if t.isAppOfArity ``Eq 3 then
      let sort ← sortName s args[0]!
      return node (if sort == "Prop" then "iff" else "eq")
        #[← encode s bound args[1]! sort, ← encode s bound args[2]! sort]
    if let .forallE n dom body bi := t then
      if ← isProp dom then
        if body.hasLooseBVars then throwError "dependent quantification over proofs"
        return node "imp" #[← encode s bound dom "Prop", ← encode s bound body "Prop"]
      let sort ← sortName s dom
      if sort == "Prop" then throwError "quantification over propositions"
      return ← withLocalDecl n bi dom fun x => do
        let v := s!"v{bound.length}"
        let sub ← encode s ((x.fvarId!, v, sort) :: bound) (body.instantiate1 x) "Prop"
        return node "all" #[toJson v, toJson sort, sub]
    if t.isAppOfArity ``Exists 2 then
      let dom := args[0]!
      let sort ← sortName s dom
      if sort == "Prop" then throwError "existential quantification over propositions"
      return ← withLocalDeclD `witness dom fun x => do
        let v := s!"v{bound.length}"
        let sub ← encode s ((x.fvarId!, v, sort) :: bound) (mkApp args[1]! x).headBeta "Prop"
        return node "ex" #[toJson v, toJson sort, sub]
  let reduced ← whnf t
  if reduced != t then return ← encode s bound reduced expect
  throwError "unsupported expression of sort {expect}: {← ppExpr t}"

private def exportTheorem (name : Name) (sectionName : String) : MetaM Json := do
  let original ← getConstInfo name
  let decl ← if name == ``Suarez.real_being_adequate then getConstInfo ``scopeSignature
    else if name == ``Suarez.actual_or_potential then getConstInfo ``actualitySignature
    else pure original
  forallTelescope decl.type fun xs conclusion => do
    let mut rawNames := #[]
    for x in xs do
      let localDecl ← getFVarLocalDecl x
      if ← isProp localDecl.type then rawNames := rawNames.push localDecl.userName.toString
    let fields := [("section", toJson sectionName), ("theorem", toJson name.toString),
      ("parameter_names", toJson rawNames)]
    try
      let mut s : Signature := {}
      let mut ps := #[]
      let mut serial := 0
      for x in xs do
        let localDecl ← getFVarLocalDecl x
        let n := localDecl.userName.toString
        let ty ← whnf localDecl.type
        if ← isProp localDecl.type then
          let f ← encode s [] localDecl.type "Prop"
          ps := ps.push (Json.mkObj [("name", toJson n), ("formula", f)])
        else if ty.isSort && !ty.isProp then
          s := {s with sorts := (x.fvarId!, s!"S{serial}_{n}") :: s.sorts}
        else
          let (args, result) ← arrowSig s localDecl.type
          let sym := {name := s!"f{serial}_{n}", args, result : Symbol}
          s := {s with syms := (x.fvarId!, sym) :: s.syms}
        serial := serial + 1
      let goal ← encode s [] conclusion "Prop"
      return Json.mkObj (fields ++ [("sorts", toJson (s.sorts.reverse.map Prod.snd)),
        ("symbols", toJson (s.syms.reverse.map Prod.snd)), ("premises", toJson ps), ("conclusion", goal)])
    catch ex =>
      return Json.mkObj (fields ++ [("skip", toJson (← ex.toMessageData.toString))])

run_cmd liftTermElabM do
  let refinedOnly := (← IO.getEnv "SUAREZ_EXPORT_REFINEMENTS") == some "1"
  let catalogue ← IO.FS.readFile "docs/suarez/sections.tsv"
  for row in (catalogue.trim.splitOn "\n").drop 1 do
    let [dm, sec, _, _, _, name, _, _] := row.splitOn "\t"
      | throwError "Bad section catalogue row: {row}"
    let selected := if refinedOnly then Name.str name.toName "withReducedPremises" else name.toName
    if !refinedOnly || (← getEnv).contains selected then
      let mut signature ← withCurrHeartbeats <| exportTheorem selected (dm ++ "." ++ sec)
      if refinedOnly then
        let .ok (.arr parameters) := signature.getObjVal? "parameter_names"
          | throwError "Missing parameter names in {name}"
        let mut recoveries := #[]
        for parameter in parameters do
          let .ok binder := parameter.getStr? | throwError "Invalid parameter name"
          let recovery := Name.str (Name.str name.toName "recoversOriginalInput") binder
          if (← getEnv).contains recovery then recoveries := recoveries.push (binder, toJson recovery.toString)
        signature := signature.setObjVal! "recoveries" (Json.mkObj recoveries.toList)
      IO.println signature.compress

end Suarez.FiniteSignatures
