import Scholasticism.Aquinas.CertaintyOfProvisionAndModesOfOccurrence

namespace Aquinas.Prima

/-- ST I. 22.2, ad 5 The ox, the law, and the reward. -/
theorem the_masters_distinction_of_governance_from_moral_legislation_limits_imputation_to_moral_agents
    (Kind : Type)
    (ox : Kind)
    (creature governed lawReceiver rational imputable : Kind → Prop)
    (beast : creature ox)
    (care : ∀ x, creature x → governed x)
    (irrational : ¬ rational ox)
    (precept : ∀ x, lawReceiver x → rational x)
    (responsibility : ∀ x, imputable x → lawReceiver x)
    : governed ox ∧ ¬ imputable ox ∧ ¬ (∀ x, governed x → lawReceiver x) := by
  have h := Lombard.universal_care_can_include_oxen_without_giving_them_the_rational_law ox creature governed lawReceiver rational beast care irrational precept
  exact ⟨h.1,fun i => h.2 (responsibility _ i),fun r => h.2 (r _ h.1)⟩

end Aquinas.Prima
