import Scholasticism.Aquinas.MoralHabitSubjects
import Scholasticism.Aquinas.TheMeasureOfHealthAndTheStabilityOfKnowledge

namespace Aquinas.ThePractisedHandAndTheHeatOfABody

/-- Instrumental training of the hands is consistent with the rational soul's
being principal. What belongs to the body secondarily need not be its original
principle of action. -/
theorem a_hand_can_be_trained_for_a_voluntary_work_without_being_its_principal_subject
    {A : Type} (natural instrumental principal trained : A → Prop) (playing : A)
    (asTool : instrumental playing) (practice : trained playing)
    (fixed : ∀ a, natural a → ¬ principal a) (tool : ∀ a, instrumental a → ¬ principal a) :
    trained playing ∧ ¬ principal playing ∧ ¬ (∀ a, trained a → principal a) := by
  have derivative := MoralHabitSubjects.body_not_principal_subject_of_an_operative_habit
    natural instrumental principal playing (Or.inr asTool) fixed tool
  exact ⟨practice, derivative, fun h => derivative (h playing practice)⟩

/-- Something that cannot be lost while this bodily constitution lasts can
still depend on changeable causes. Comparative durability is compatible with
eventual loss, even when another condition would already be gone. -/
theorem endurance_while_the_present_subject_lasts_and_endurance_longer_than_another_condition_are_relative :
    let sameConstitution := fun t : Nat => t < 3
    let retained := fun t : Nat => t < 3
    let transient := fun t : Nat => t < 1
    (∀ t, sameConstitution t → retained t) ∧ retained 2 ∧ ¬ transient 2 ∧
    ¬ (∀ t, retained t) := by
  exact ⟨fun _ h => h, by decide, by decide, fun h => (by decide : ¬ (3 < 3)) (h 3)⟩

/-- A possible use of the name 'habit' for an inveterate bodily condition
does not license giving the strong name to every bodily disposition. This is
the distinction at issue in the comparison with the Greek of Categories 9a. -/
theorem a_qualified_name_for_chronic_illness_does_not_make_every_bodily_disposition_a_habit_without_qualification
    {D : Type} (bodily longLasting mayBeCalled strictlyHabit : D → Prop) (chronic short : D)
    (qualified : ∀ d, bodily d → longLasting d → mayBeCalled d)
    (inveterate : bodily chronic ∧ longLasting chronic) (temporary : bodily short ∧ ¬ strictlyHabit short) :
    mayBeCalled chronic ∧ ¬ (∀ d, bodily d → strictlyHabit d) := by
  exact ⟨qualified chronic inveterate.1 inveterate.2, fun h => temporary.2 (h short temporary.1)⟩

/-- A single wording can introduce an example or a comparison; the independent
Physics inclusion of bodily health makes an exclusively psychological reading
inconsistent with the two texts read together. -/
theorem an_explicit_bodily_instance_overrules_an_exclusively_psychological_reading_of_the_examples
    {Q : Type} (instanceOfFirst psychological introducedAsExample : Q → Prop) (health virtue : Q)
    (instances : instanceOfFirst health ∧ ¬ psychological health)
    (wording : introducedAsExample health ∧ introducedAsExample virtue) :
    introducedAsExample health ∧ introducedAsExample virtue ∧ ¬ (∀ q, instanceOfFirst q → psychological q) := by
  exact ⟨wording.1, wording.2, fun h => instances.2 (h health instances.1)⟩

/-- If completed heating necessarily left the third class, the resulting heat
could never be one of Aristotle's affective qualities. The example challenges
the proposed consequence independently of its account of the process. -/
theorem heat_as_an_existing_affective_quality_refutes_assigning_every_completed_change_exclusively_to_the_first_kind
    {Q : Type} (completed third exclusiveFirst : Q → Prop) (heat : Q)
    (actual : completed heat ∧ third heat) (incompatible : ∀ q, exclusiveFirst q → ¬ third q) :
    ¬ (∀ q, completed q → exclusiveFirst q) := by
  exact fun h => incompatible heat (h heat actual.1) actual.2

/-- In Porphyry's dialogue the capacity to heat another distinguishes two
cases. In Aquinas's objection a greater participation of the same form need
not give a different formal species. These observations answer different
questions about the same increase. -/
theorem acquisition_of_the_power_to_warm_another_can_leave_the_formal_kind_of_heat_unchanged :
    let transmits := fun level : Nat => 2 ≤ level
    let heatKind := fun _ : Nat => true
    ¬ transmits 1 ∧ transmits 2 ∧ heatKind 1 = heatKind 2 ∧
    ¬ (∀ a b, transmits a ≠ transmits b → heatKind a ≠ heatKind b) := by
  have difference : (2 ≤ 1) ≠ (2 ≤ 2) := fun e => (by decide : ¬ (2 ≤ 1)) (e.symm ▸ Nat.le_refl 2)
  exact ⟨by decide, by decide, rfl, fun h => h 1 2 difference rfl⟩

/-- A change in hot and cold can change their fit to the animal. The immediate
alteration concerns the affective qualities; the consequent health judgment
uses the prerequisite measure supplied by the subject's nature. -/
theorem change_in_the_proportion_of_bodily_qualities_can_change_health_while_heat_remains_in_both_states
    {S : Type} (warm disposition fits ordered well : S → Prop) (before after : S)
    (both : warm before ∧ warm after) (d : disposition before) (f : fits before) (g : ¬ fits after)
    (orientation : ∀ s, disposition s → ordered s)
    (norm : ∀ s, ordered s → fits s → well s) (needed : ∀ s, well s → fits s) :
    warm before ∧ warm after ∧ well before ∧ ¬ well after ∧ before ≠ after := by
  have health := TheMeasureOfHealthAndTheStabilityOfKnowledge.the_presence_of_heat_in_two_subjects_does_not_settle_whether_both_are_well_disposed
    warm disposition fits ordered well before after both d f g orientation norm needed
  exact ⟨health.1, health.2.1, health.2.2.1, health.2.2.2.1, fun same => g (same ▸ f)⟩

end Aquinas.ThePractisedHandAndTheHeatOfABody
