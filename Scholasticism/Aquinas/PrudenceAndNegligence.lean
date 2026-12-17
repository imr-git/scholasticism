import Scholasticism.Aquinas.PrudenceAndImprudence

namespace Aquinas.PrudenceAndNegligence

/-- II-II.54.1, co.. Failure to give an act attention can occur where no duty of attention attached, distinguishing omission from negligence. -/
theorem negligence_requires_attention_that_was_due
    {A : Type}
    (unattended dueAttention negligent : A → Prop)
    (matter : A)
    (omission : unattended matter)
    (outsideDuty : ¬ dueAttention matter)
    (privation : ∀ a, negligent a → dueAttention a) :
    unattended matter ∧ ¬ negligent matter := ⟨omission, fun h => outsideDuty (privation matter h)⟩

/-- II-II.54.2, co.. The lack of required solicitude in carrying a judgment into execution affects the act of prudence that commands. -/
theorem negligence_opposes_prudence_through_its_principal_act
    {A : Type}
    (negligent lacksDueSolicitude commandsRightly : A → Prop)
    (act : A)
    (neglect : negligent act)
    (omission : ∀ a, negligent a → lacksDueSolicitude a)
    (diligence : ∀ a, commandsRightly a → ¬ lacksDueSolicitude a) :
    ¬ commandsRightly act := fun h => diligence act h (omission act neglect)

/-- II-II.54.3, co.. Negligence can reach mortal gravity in the case Aquinas describes when what is culpably omitted is necessary for salvation. -/
theorem the_weight_of_what_is_left_undone_bears_on_the_gravity_of_negligence
    {A : Type}
    (culpablyOmitted necessaryForSalvation grave : A → Prop)
    (duty : A)
    (omission : culpablyOmitted duty)
    (matter : necessaryForSalvation duty)
    (criterion : ∀ a, culpablyOmitted a → necessaryForSalvation a → grave a) :
    ∃ a, necessaryForSalvation a ∧ grave a := ⟨duty, matter, criterion duty omission matter⟩

end Aquinas.PrudenceAndNegligence
