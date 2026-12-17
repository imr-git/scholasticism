import Scholasticism.Aquinas.MoralVirtuePassion
import Scholasticism.Aquinas.JusticeAsVirtue

namespace Aquinas.WhatJusticeOrdersAndWhatFollowsItsExercise

/-- A due transaction supplies a rationally ordered operation of will.
This is enough to disprove that all moral subject matter is a passion. -/
theorem the_due_transaction_is_a_counterexample_to_the_universal_claim_about_passions
    {A : Type} (willed ordered matter passion : A → Prop) (payment : A) (will : willed payment)
    (justice : ordered payment) (range : ∀ a, ordered a → matter a) (subject : ∀ a, willed a → ¬ passion a) :
    (matter payment ∧ ¬ passion payment) ∧ ¬ (∀ a, matter a → passion a) := by
  have witness := MoralVirtuePassion.will_can_be_ordered_without_sensitive_movement
    willed ordered matter passion payment will justice range subject
  obtain ⟨other,moral,nonpassion⟩ := witness
  exact ⟨⟨range payment justice,subject payment will⟩,fun h => nonpassion (h other moral)⟩

/-- Something can be due to another by the act of transfer. The agent's
pleasure in completing it can accompany the act without determining whose
due it is. -/
theorem delight_in_a_transfer_does_not_identify_the_person_to_whom_it_is_due
    {A P : Type} (transfers orders : A → P → Prop) (pleases : A → Prop) (action : A) (creditor stranger : P)
    (payment : transfers action creditor) (relation : ∀ a p, transfers a p → orders a p)
    (pleasure : pleases action) (other : ¬ orders action stranger) :
    (∃ a, transfers a creditor ∧ orders a creditor) ∧ (pleases action ∧ orders action creditor) ∧
    ¬ (∀ a p, pleases a → orders a p) := by
  exact ⟨JusticeAsVirtue.external_operations_can_order_one_person_immediately_to_another
    transfers orders action creditor payment relation,⟨pleasure,relation action creditor payment⟩,
    fun h => other (h action stranger pleasure)⟩

/-- The sensitive appetite and the will both participate in reason.
Sharing this qualification is insufficient to give the two the same
characteristic operation. -/
theorem participation_in_reason_can_be_common_to_two_powers_that_differ_as_subjects_of_passion
    {P : Type} (participates undergoes : P → Prop) (sensitive will : P)
    (shared : participates sensitive ∧ participates will) (feels : undergoes sensitive) (volition : ¬ undergoes will) :
    sensitive ≠ will ∧ (∃ p, participates p ∧ undergoes p) ∧ ¬ (∀ p, participates p → undergoes p) := by
  exact ⟨fun eq => volition (eq ▸ feels),⟨sensitive,shared.1,feels⟩,fun h => volition (h will shared.2)⟩

/-- Consequent delight can be common to all three virtues in the comparison
while only courage and temperance have passions as their proper matter. -/
inductive ExampleVirtue where
  | courage | temperance | justice
  deriving DecidableEq

theorem what_accompanies_the_exercise_of_each_virtue_need_not_be_the_proper_matter_of_each :
    let delights := fun (_v : ExampleVirtue) => True
    let passionIsMatter := fun v : ExampleVirtue => v ≠ .justice
    (∀ v, delights v) ∧ (passionIsMatter .courage ∧ passionIsMatter .temperance) ∧
    (delights .justice ∧ ¬ passionIsMatter .justice) ∧ ¬ (∀ v, delights v → passionIsMatter v) := by
  exact ⟨fun _ => trivial,⟨by decide,by decide⟩,⟨trivial,by decide⟩,fun h => h .justice trivial rfl⟩

end Aquinas.WhatJusticeOrdersAndWhatFollowsItsExercise
