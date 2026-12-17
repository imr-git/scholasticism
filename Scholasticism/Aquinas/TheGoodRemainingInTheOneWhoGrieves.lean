import Scholasticism.Aquinas.MoralSorrowValue
import Scholasticism.Aquinas.ForceConsentAndFear
import Scholasticism.Lombard.FirstEvilAndPrivationArguments

namespace Aquinas.TheGoodRemainingInTheOneWhoGrieves

/-- Sorrow disturbs repose. Given an evil already present, the same
response can attest sound perception and a due rejection of harm. -/
theorem the_loss_of_repose_and_the_fitting_rejection_of_an_evil_can_belong_to_one_response
    {E : Type} (injury : E) (present recognizes rejects sorrows rests fitting : E → Prop)
    (evil : present injury) (awareness : recognizes injury) (refusal : rejects injury)
    (absence : ∀ e, ¬ sorrows e → ¬ recognizes e ∨ ¬ rejects e)
    (disturbance : ∀ e, sorrows e → ¬ rests e)
    (due : ∀ e, present e → recognizes e → rejects e → fitting e) :
    (sorrows injury ∧ ¬ rests injury ∧ fitting injury) ∧ ¬ (∀ e, ¬ rests e → ¬ fitting e) := by
  have grief := MoralSorrowValue.sorrow_fitting_given_an_evil recognizes rejects sorrows injury awareness refusal absence
  have disturbed := disturbance injury grief
  have apt := due injury evil awareness refusal
  exact ⟨⟨grief,disturbed,apt⟩,fun all => all injury disturbed apt⟩

/-- Augustine infers surviving good from the existence of grief at a loss.
Lombard's privation argument then distinguishes the remaining good from
a good that the corruption took away. -/
theorem the_mourning_itself_can_attest_a_good_surviving_the_loss
    {G : Type} (heldBefore heldAfter : G → Prop) (grieves harmed : Prop)
    (sorrow : grieves) (privation : ¬ (∃ g, heldAfter g) → ¬ grieves)
    (injury : harmed) (intact : (∀ g, heldBefore g → heldAfter g) → ¬ harmed) :
    ∃ lost remaining, heldBefore lost ∧ ¬ heldAfter lost ∧ heldAfter remaining ∧ lost ≠ remaining := by
  have survival : ∃ g, heldAfter g := Classical.byContradiction (fun none => privation none sorrow)
  exact Lombard.corruption_that_harms_a_surviving_nature_distinguishes_a_lost_good_from_a_remaining_good
    heldBefore heldAfter harmed injury intact survival

/-- Proverbs censures an agent who rejoices in wrongdoing. Identifying
the fault as the object rejected and supplying a norm of due refusal
are needed for the contrary response to be good. -/
theorem censure_of_delight_in_wrongdoing_requires_a_norm_to_commend_the_contrary_sorrow :
    (∃ grievesOverDeed rejectsItsWrong : Bool → Prop,
      grievesOverDeed false ∧ ¬ rejectsItsWrong false ∧ grievesOverDeed true ∧ rejectsItsWrong true) ∧
    (∀ {T : Type} (person : T) (wrongdoer grieves refusesDeed fitting : T → Prop),
      wrongdoer person → grieves person → refusesDeed person →
      (∀ t, wrongdoer t → grieves t → refusesDeed t → fitting t) → fitting person) := by
  exact ⟨⟨fun _ => True,fun t => t = true,by decide⟩,
    fun person _ _ _ _ fault grief refusal norm => norm person fault grief refusal⟩

/-- The comparison with throwing cargo overboard concerns the action
one chooses here and now. The proof also permits withholding approval
from shame taken without the prior shameful deed. -/
theorem conditional_approval_of_shame_can_follow_the_same_order_as_jettison_in_a_storm
    {S A : Type} (storm calm : S) (cargo : A) (chooses refuses : S → A → Prop)
    (actual : chooses storm cargo) (otherwise : refuses calm cargo)
    (opposition : ∀ s a, refuses s a → ¬ chooses s a)
    (shameDue : Bool → Prop) (givenFault : shameDue true) (innocence : ¬ shameDue false) :
    (chooses storm cargo ∧ ¬ (∀ s, chooses s cargo)) ∧ (shameDue true ∧ ¬ (∀ s, shameDue s)) := by
  have decision := ForceConsentAndFear.a_mixed_choice_retains_the_actual_course_and_the_qualified_refusal
    storm calm cargo chooses refuses actual otherwise opposition
  exact ⟨⟨decision.1,decision.2.2⟩,givenFault,fun all => innocence (all false)⟩

/-- One may avoid the injurious object and preserve the capacity to
notice it. The distinction applies equally to a bodily warning and
the inward refusal of a fault. -/
theorem avoiding_injury_is_compatible_with_valuing_the_power_to_detect_it
    {T : Type} (bodily inward : T) (rejectsHarm valuesDiscernment avoidsDiscernment : T → Prop)
    (both : rejectsHarm bodily ∧ rejectsHarm inward)
    (discerns : valuesDiscernment bodily ∧ valuesDiscernment inward)
    (keeps : ∀ e, valuesDiscernment e → ¬ avoidsDiscernment e) :
    (rejectsHarm bodily ∧ ¬ avoidsDiscernment bodily) ∧
      (rejectsHarm inward ∧ ¬ avoidsDiscernment inward) ∧
      ¬ (∀ e, rejectsHarm e → avoidsDiscernment e) := by
  have body := keeps bodily discerns.1
  exact ⟨⟨both.1,body⟩,⟨both.2,keeps inward discerns.2⟩,fun all => body (all bodily both.1)⟩

end Aquinas.TheGoodRemainingInTheOneWhoGrieves
