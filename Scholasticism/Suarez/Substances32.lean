/-! Disputation XXXII.

What distinguishes substances from features that belong to them? The relevant dependence is a
dependence on a bearer, which differs from the causal dependence of every creature on God.

Section arguments and Latin references are indexed in docs/suarez/substances.md. -/

namespace Suarez.DMXXXII

/-- DM XXXII.1, §§4–12, 14–19. -/
theorem division_by_accidental_affection {α : Type u}
    (AptToAffectAccidentally : α → α → Prop)
    (SubstantialOrder AccidentalOrder : α → Prop)
    (x : α)
    (substance_criterion : (¬ (∃ y, AptToAffectAccidentally x y)) ↔ SubstantialOrder x)
    (accident_criterion : (∃ y, AptToAffectAccidentally x y) ↔ AccidentalOrder x) :
    (SubstantialOrder x ∨ AccidentalOrder x) ∧ ¬ (SubstantialOrder x ∧ AccidentalOrder x) := by
  constructor
  · by_cases ha : ∃ y, AptToAffectAccidentally x y
    · exact Or.inr (accident_criterion.mp ha)
    · exact Or.inl (substance_criterion.mp ha)
  · exact fun h => substance_criterion.mpr h.1 (accident_criterion.mpr h.2)

/-- DM XXXII.1, §§11–19. -/
theorem incomplete_modes_remain_within_the_division {α : Type u}
    (OnlyCompletes ClassifiedUnder : α → α → Prop)
    (IndependentBasicCategory SubstantialKind AccidentalKind : α → Prop)
    (m k : α)
    (completes_kind : OnlyCompletes m k)
    (classification_by_role : ∀ x y, OnlyCompletes x y → ClassifiedUnder x y)
    (dependent_classification : ∀ x y, ClassifiedUnder x y → ¬ IndependentBasicCategory x)
    (underlying_division : SubstantialKind k ∨ AccidentalKind k) :
    ¬ IndependentBasicCategory m ∧ ((∃ y, ClassifiedUnder m y ∧ SubstantialKind y) ∨ (∃ y, ClassifiedUnder m y ∧ AccidentalKind y)) := by
  have reduced := classification_by_role m k completes_kind
  exact ⟨dependent_classification m k reduced, underlying_division.elim (fun hs => Or.inl ⟨k,reduced,hs⟩) (fun ha => Or.inr ⟨k,reduced,ha⟩)⟩

/-- DM XXXII.2, §§12–18, 21–25, 33–35. -/
theorem the_priority_internal_to_attribution {α : Type u}
    (RealAccidentOf DependsByNatureOnBearer : α → α → Prop)
    (ExistsIntrinsically : α → Prop)
    (a s : α)
    (accident_of_bearer : RealAccidentOf a s)
    (intrinsic_being_and_orientation : ∀ x y, RealAccidentOf x y → ExistsIntrinsically x ∧ DependsByNatureOnBearer x y)
    (dependence_asymmetric : ∀ x y, DependsByNatureOnBearer x y → ¬ DependsByNatureOnBearer y x)
    (bearer_exists : ExistsIntrinsically s) :
    (ExistsIntrinsically a ∧ ExistsIntrinsically s) ∧ (DependsByNatureOnBearer a s ∧ ¬ DependsByNatureOnBearer s a) := by
  obtain ⟨being, ordered⟩ := intrinsic_being_and_orientation a s accident_of_bearer
  exact ⟨⟨being, bearer_exists⟩, ordered, dependence_asymmetric a s ordered⟩

end Suarez.DMXXXII
