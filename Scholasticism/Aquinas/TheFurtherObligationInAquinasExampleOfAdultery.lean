import Scholasticism.Aquinas.ThePlaceOfATakingAndItsAmount

namespace Aquinas.TheFurtherObligationInAquinasExampleOfAdultery

/-- I-II.73.7 co. The comparison adds a wrong to an existing marriage. The two actions can share the first classification and differ under this further obligation. -/
theorem a_breach_of_marital_fidelity_can_add_a_wrong_of_justice_to_an_act_already_classified_by_its_end
    {A K : Type} (adultery simple : A) (firstKind : A → K) (breach : A → Prop)
    (shared : firstKind adultery = firstKind simple) (violated : breach adultery)
    (absent : ¬ breach simple) :
    (firstKind adultery = firstKind simple ∧ adultery ≠ simple) ∧
    ¬ (∀ a b, firstKind a = firstKind b → (breach a ↔ breach b)) := by
  have further := ThePlaceOfATakingAndItsAmount.what_is_incidental_to_one_description_can_enter_a_more_specific_rational_object
    adultery simple firstKind breach shared violated absent
  exact ⟨⟨further.1, fun eq => absent (eq ▸ violated)⟩, further.2⟩

end Aquinas.TheFurtherObligationInAquinasExampleOfAdultery
