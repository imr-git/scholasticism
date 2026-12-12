import Scholasticism.Aquinas.TheThirdDayTheCausalInstitutionOfPlantsAndTheirLaterGrowth
import Scholasticism.Lombard.FirstCreationArguments

namespace Aquinas.Prima

/-- ST I. 63.3, s. c. What the argument from a former dwelling settles. -/
theorem the_ascent_read_in_isaiahs_taunt_does_not_multiply_the_place_of_origin_and_requires_a_further_account_of_the_desire
    (Kind : Type)
    (empyrean divineHeight object : Kind)
    (has seeks : Kind → Prop)
    (residence : Prop)
    (initial : residence)
    (placement : residence → has empyrean)
    (creature : ¬ has divineHeight)
    (desire : seeks object)
    (newEnd : ∀ x, seeks x → ¬ has x)
    (alternatives : object = empyrean ∨ object = divineHeight)
    : (has empyrean ∧ ¬ seeks empyrean) ∧ (object = divineHeight ∧ ¬ has divineHeight) ∧ object ≠ empyrean := by
  have h := Lombard.isaiahs_ascent_cannot_be_a_first_entry_into_the_heaven_already_possessed_but_can_name_a_desired_height empyrean divineHeight object has seeks residence initial placement creature desire newEnd alternatives
  exact ⟨h.1,⟨h.2.1.1,h.2.1.2.2⟩,h.2.2.2⟩

/-- ST I. 68.4, co. The divine height in Isaiah’s words. -/
theorem the_appellation_heaven_can_apply_to_the_empyrean_and_to_the_spiritual_height_desired_without_identifying_them
    (Kind : Type)
    (empyrean divineHeight object : Kind)
    (has seeks calledHeaven : Kind → Prop)
    (residence : Prop)
    (initial : residence)
    (placement : residence → has empyrean)
    (creature : ¬ has divineHeight)
    (desire : seeks object)
    (newEnd : ∀ x, seeks x → ¬ has x)
    (alternatives : object = empyrean ∨ object = divineHeight)
    (names : calledHeaven empyrean ∧ calledHeaven divineHeight)
    : (calledHeaven empyrean ∧ calledHeaven object ∧ object ≠ empyrean) ∧ ¬ (∀ x y, calledHeaven x → calledHeaven y → x = y) := by
  have h := the_ascent_read_in_isaiahs_taunt_does_not_multiply_the_place_of_origin_and_requires_a_further_account_of_the_desire Kind empyrean divineHeight object has seeks residence initial placement creature desire newEnd alternatives
  have name : calledHeaven object := h.2.1.1.symm ▸ names.2
  exact ⟨⟨names.1,name,h.2.2⟩,fun law => h.2.2 (law _ _ name names.1)⟩

end Aquinas.Prima
