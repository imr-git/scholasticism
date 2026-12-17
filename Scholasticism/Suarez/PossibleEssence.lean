import Scholasticism.Suarez.DM_II_4
import Scholasticism.Suarez.Substances31

namespace Suarez

/-- Read I.1 §26 and II.4 §§5, 7, 11–12 with XXXI.2 §§1–4, 7–11 and
    LIV.1 §§4–10. Fix a producible creature considered before its production.
    Its capacity to exist puts it in scope. That same capacity excludes the
    classification reserved for a represented entity incapable of existence. -/
theorem unproduced_creature_in_scope_of_tests {α : Type u} (s : SubjectMatter α)
    (b : SensesOfBeing α) (e : ScopeTests s)
    (catalogue : ∃ p, Adequate s.inScope (s.covers p))
    (nominal : ∀ x, s.realBeing x ↔ b.canExist x)
    (canBeProduced conceivedAsPossible : α → Prop) (producedBy : α → α → Prop)
    (x : α) (requiresProduction : b.actuallyExists x → ∃ a, producedBy x a)
    (unproduced : ¬ ∃ a, producedBy x a) (producible : canBeProduced x)
    (intelligibility : canBeProduced x → conceivedAsPossible x)
    (aptitude : canBeProduced x → b.canExist x)
    (reasonOnly : s.isThoughtConstruct x → ¬ b.canExist x) :
    s.inScope x ∧ b.merelyPossible x ∧ conceivedAsPossible x ∧ ¬ s.isThoughtConstruct x := by
  obtain ⟨notActual, intelligible⟩ := DMXXXI.possible_essence_before_production
    b.actuallyExists canBeProduced conceivedAsPossible producedBy x
    requiresProduction unproduced intelligibility producible
  have essence := aptitude producible
  have scope := real_being_adequate_of_tests e catalogue
  exact ⟨(scope x).mp ((nominal x).mpr essence), ⟨essence, notActual⟩,
    intelligible, fun h => reasonOnly h essence⟩

/-- The original presentation also supplies an excluded intentional object. -/
theorem unproduced_creature_in_scope {α : Type u} (s : SubjectMatter α)
    (b : SensesOfBeing α) (e : ScopeEvidence s)
    (catalogue : ∃ p, Adequate s.inScope (s.covers p))
    (nominal : ∀ x, s.realBeing x ↔ b.canExist x)
    (canBeProduced conceivedAsPossible : α → Prop) (producedBy : α → α → Prop)
    (x : α) (requiresProduction : b.actuallyExists x → ∃ a, producedBy x a)
    (unproduced : ¬ ∃ a, producedBy x a) (producible : canBeProduced x)
    (intelligibility : canBeProduced x → conceivedAsPossible x)
    (aptitude : canBeProduced x → b.canExist x)
    (reasonOnly : s.isThoughtConstruct x → ¬ b.canExist x) :
    s.inScope x ∧ b.merelyPossible x ∧ conceivedAsPossible x ∧ ¬ s.isThoughtConstruct x := by
  obtain ⟨notActual, intelligible⟩ := DMXXXI.possible_essence_before_production
    b.actuallyExists canBeProduced conceivedAsPossible producedBy x
    requiresProduction unproduced intelligibility producible
  have essence := aptitude producible
  have scope := real_being_adequate e catalogue
  exact ⟨(scope x).mp ((nominal x).mpr essence), ⟨essence, notActual⟩,
    intelligible, fun h => reasonOnly h essence⟩

end Suarez
