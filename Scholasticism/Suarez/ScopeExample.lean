import Scholasticism.Suarez.DM_II_4

/-! A finite interpretation of the selected passages. Each constructor names
    a topic of thought. Actual existence is a separate predicate. -/

namespace Suarez.ScopeExample

inductive Topic where
  | god | intelligence | possibleHorse | quantity | blindness | heap

open Topic

def hasRealEssence : Topic → Prop
  | god | intelligence | possibleHorse | quantity => True
  | blindness | heap => False

def subject : SubjectMatter Topic where
  direct x := x ≠ blindness ∧ x ≠ heap
  realBeing := hasRealEssence
  beingOfReason x := x = blindness
  mereAggregate x := x = heap
  substance x := x = god ∨ x = intelligence ∨ x = possibleHorse
  immaterial x := x = god ∨ x = intelligence
  inCategory x := x = intelligence ∨ x = possibleHorse ∨ x = quantity
  god := god

theorem scope_evidence : ScopeEvidence subject where
  god_direct := by simp [subject]
  god_substance := Or.inl rfl
  god_outside_categories := by simp [subject]
  real_accident := ⟨quantity, by simp [subject], by simp [subject]⟩
  being_of_reason := ⟨blindness, rfl, by simp [subject]⟩
  mere_aggregate := ⟨heap, rfl, by simp [subject]⟩

private theorem real_being_fits : Adequate subject.direct subject.realBeing := by
  intro x
  cases x <;> simp [subject, hasRealEssence]

theorem adequate_iff_real_being (p : Proposal) :
    Adequate subject.direct (subject.covers p) ↔ p = .realBeing := by
  constructor
  · exact only_real_being scope_evidence p
  · intro eqReal
    cases eqReal
    exact real_being_fits

def senses : SensesOfBeing Topic where
  hasRealEssence := hasRealEssence
  actuallyExists x := x = god ∨ x = intelligence ∨ x = quantity
  actual_has_essence x := by cases x <;> simp [hasRealEssence]

theorem possible_horse : senses.potentialOnly possibleHorse := by
  simp [SensesOfBeing.potentialOnly, senses, hasRealEssence]

theorem actuality_is_inadequate : ¬ Adequate subject.direct senses.actuallyExists :=
  actual_existence_too_narrow senses subject.direct real_being_fits possible_horse

/-- A countermodel to deriving the catalogue premise from the scope evidence.
    Keep all seven proposals fixed and grant direct treatment only to actuals. -/
def actualOnlyScope : SubjectMatter Topic :=
  { subject with direct := senses.actuallyExists }

theorem actual_only_evidence : ScopeEvidence actualOnlyScope where
  god_direct := Or.inl rfl
  god_substance := scope_evidence.god_substance
  god_outside_categories := scope_evidence.god_outside_categories
  real_accident := ⟨quantity, Or.inr (Or.inr rfl), by simp [actualOnlyScope, subject]⟩
  being_of_reason := ⟨blindness, rfl, by simp [actualOnlyScope, senses]⟩
  mere_aggregate := ⟨heap, rfl, by simp [actualOnlyScope, senses]⟩

theorem actual_only_no_adequate_proposal :
    ¬ ∃ p, Adequate actualOnlyScope.direct (actualOnlyScope.covers p) := by
  intro catalogue
  have fit := real_being_adequate actual_only_evidence catalogue
  exact possible_horse.2 ((fit possibleHorse).mp possible_horse.1)

end Suarez.ScopeExample
