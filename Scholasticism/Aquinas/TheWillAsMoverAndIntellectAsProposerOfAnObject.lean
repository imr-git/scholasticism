import Scholasticism.Aquinas.TheObjectOfWillingAndTheDirectionOfAttention
import Scholasticism.Aquinas.SubstantialFormAndThePowersThatExercisePersonalActs

namespace Aquinas.TheWillAsMoverAndIntellectAsProposerOfAnObject

/-- I-II.83.3, arg. 1. The objection presumes that identifying the cause of a condition automatically identifies its primary subject among the recipient’s powers. -/
theorem a_rule_making_the_causing_power_the_primary_subject_would_point_to_the_power_exercised_in_generation
    {P : Type}
    (generative : P)
    (exercisesCause firstSubject : P → Prop)
    (birth : exercisesCause generative)
    (switch : ∀ p, exercisesCause p → firstSubject p) :
    firstSubject generative := switch _ birth

/-- I-II.83.3, ad 1. Aquinas locates the act in the parent rather than the child. Attribution of an act to a kind of power leaves its personal bearer to be specified. -/
theorem a_parents_act_of_generation_does_not_imply_that_the_childs_own_generative_power_was_the_agent_of_its_origin
    {P : Type}
    (parent child : P)
    (generatedFrom : P → P → Prop)
    (activeAtOrigin : P → Prop)
    (birth : generatedFrom child parent)
    (acts : activeAtOrigin parent)
    (childCase : ¬ activeAtOrigin child) :
    (generatedFrom child parent ∧ activeAtOrigin parent ∧ ¬ activeAtOrigin child) ∧ ¬ (∀ p q, generatedFrom p q → activeAtOrigin q → activeAtOrigin p) := ⟨⟨birth,acts,childCase⟩,fun all => childCase (all _ _ birth acts)⟩

/-- I-II.83.3, arg. 2. The objection traces transmission through bodily origin and applies its order to all the powers. -/
theorem the_closer_relation_of_an_organic_sense_to_bodily_generation_obtains_priority_over_will_only_if_proximity_to_flesh_measures_every_priority
    {P : Type}
    (sense will : P)
    (nearerBody priorSubject : P → P → Prop)
    (organ : nearerBody sense will)
    (transfer : ∀ p q, nearerBody p q → priorSubject p q) :
    priorSubject sense will := transfer _ _ organ

/-- I-II.83.3, ad 2. Aquinas distinguishes the process leading from body to soul from the process leading from soul to powers. Proximity to bodily material and proximity to the essence are different grounds of order. -/
theorem the_relative_priority_of_sense_and_will_can_reverse_between_the_order_of_generation_and_the_order_of_perfection
    {P : Type}
    (sense will : P)
    (nearerBody nearerEssence : P → P → Prop)
    (generation : nearerBody sense will)
    (perfection : nearerEssence will sense)
    (asymmetry : ∀ p q, nearerEssence p q → ¬ nearerEssence q p) :
    (nearerBody sense will ∧ nearerEssence will sense) ∧ ¬ (∀ p q, nearerBody p q → nearerEssence p q) := ⟨⟨generation,perfection⟩,fun all => asymmetry _ _ perfection (all _ _ generation)⟩

/-- I-II.83.3, arg. 3. The objection begins from the intelligible good as object of willing and assigns the same priority to the condition that disposes to sinful exercise. -/
theorem the_priority_of_intellect_in_presenting_the_good_transfers_to_priority_in_every_fault_only_upon_identifying_order_of_presentation_with_order_of_exercise
    {P : Type}
    (intellect will : P)
    (presents firstInFault : P → P → Prop)
    (object : presents intellect will)
    (identification : ∀ p q, presents p q → firstInFault p q) :
    firstInFault intellect will := identification _ _ object

/-- I-II.83.3, ad 3. The reply invokes the Prima’s two directed relations. The order selected by inclination to exercise is active causation; the intelligible good remains prior in presentation. -/
theorem intellects_priority_in_presenting_and_wills_priority_in_directing_the_exercise_of_thought_do_not_put_intellect_first_as_mover_of_a_sinful_act
    {P : Type}
    (intellect will : P)
    (presents directs final active : P → P → Prop)
    (presentation : presents intellect will)
    (attention : directs will intellect)
    (purpose : ∀ p q, presents p q → final p q)
    (command : ∀ p q, directs p q → active p q)
    (finalOrder : ∀ p q, final p q → ¬ final q p)
    (executiveOrder : ∀ p q, active p q → ¬ active q p) :
    (final intellect will ∧ active will intellect) ∧ ¬ (∀ p q, final p q → active p q) := by
  have r := Aquinas.Prima.will_and_intellect_can_each_move_the_other_without_a_cycle_in_either_mode_of_causation P intellect will presents directs final active presentation attention purpose command finalOrder executiveOrder
  exact ⟨r.1,fun all => r.2.2 (all _ _ r.1.1)⟩

/-- I-II.83.3, s. c.. Anselm describes injustice by reference to an absent rectitude owed in the rational will. Aquinas transfers the power concerned in justice to the opposing disorder considered in that respect. -/
theorem anselms_rectitude_due_to_the_will_locates_its_corresponding_privation_in_the_same_power_under_the_respect_of_willing
    {P : Type}
    (will : P)
    (oughtToHaveRectitude possesses lostRightOrder : P → Prop)
    (debt : oughtToHaveRectitude will)
    (absence : ¬ possesses will)
    (privation : ∀ p, oughtToHaveRectitude p → ¬ possesses p → lostRightOrder p) :
    (lostRightOrder will ∧ ¬ possesses will) ∧ ¬ (∀ p, oughtToHaveRectitude p → possesses p) := ⟨⟨privation _ debt absence,absence⟩,fun all => absence (all _ debt)⟩

/-- I-II.83.3, co.. The determination indexes the two orders. Being the immediate bearer of the inherited condition does not imply being a distinct elective power. -/
theorem inherence_in_the_souls_essence_and_priority_of_the_will_among_powers_are_consistent_because_the_second_priority_concerns_inclination_to_act
    {P : Type}
    (will essence : P)
    (firstInclination primaryPower primaryInherence : P → Prop)
    (source : firstInclination will)
    (order : ∀ p, firstInclination p → primaryPower p)
    (inherence : primaryInherence essence)
    (distinction : ¬ primaryPower essence) :
    (primaryPower will ∧ primaryInherence essence) ∧ ¬ (∀ p, primaryInherence p → primaryPower p) := by
  have r := Aquinas.MoralOriginalSubject.priority_among_powers_follows_priority_of_inclination firstInclination primaryPower primaryInherence will essence source order inherence
  exact ⟨r,fun all => distinction (all _ r.2)⟩

end Aquinas.TheWillAsMoverAndIntellectAsProposerOfAnObject
