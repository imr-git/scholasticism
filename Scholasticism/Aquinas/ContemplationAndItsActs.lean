import Scholasticism.Aquinas.OrderingALife

namespace Aquinas.ContemplationAndItsActs

/-- II-II.180.1, co.. Intellectual consideration and its appetitive motive enter at different stages of contemplation. -/
theorem love_can_move_the_intellect_to_contemplate_and_delight_can_follow
    {P T : Type}
    (loves studies delightsIn : P → T → Prop)
    (person : P)
    (truth : T)
    (affection : loves person truth)
    (intent : ∀ p t, loves p t → studies p t)
    (delightInLovedTruth : ∀ p t, loves p t → studies p t → delightsIn p t) :
    studies person truth ∧ delightsIn person truth := ⟨intent person truth affection, delightInLovedTruth person truth affection (intent person truth affection)⟩

/-- II-II.180.2, co.. Aquinas assigns moral virtue a preparatory role through restraint of passions that disturb attention. -/
theorem quieting_an_impediment_disposes_a_person_to_contemplation
    {V : Type}
    (restrainsDisturbance removesImpediment disposesToContemplation : V → Prop)
    (virtue : V)
    (discipline : restrainsDisturbance virtue)
    (obstacle : ∀ v, restrainsDisturbance v → removesImpediment v)
    (preparation : ∀ v, removesImpediment v → disposesToContemplation v) :
    disposesToContemplation virtue := preparation virtue (obstacle virtue discipline)

/-- II-II.180.3, co.. Receiving principles and drawing consequences can converge upon one truth contemplated at the end of human inquiry. -/
theorem several_acts_of_inquiry_can_terminate_in_one_consideration_of_truth
    {A T : Type}
    (prepares : A → T → Prop)
    (reception reasoning : A)
    (truth : T)
    (learns : prepares reception truth)
    (deduces : prepares reasoning truth)
    (stages : reception ≠ reasoning) :
    ∃ t, ∃ a b, a ≠ b ∧ prepares a t ∧ prepares b t := ⟨truth, reception, reasoning, stages, learns, deduces⟩

/-- II-II.180.4, co.. Aquinas distinguishes a subordinate consideration of effects from their divine cause as the principal object. -/
theorem considering_a_created_effect_can_serve_the_contemplation_of_divine_truth
    {O : Type}
    (effectOf leadsTo : O → O → Prop)
    (principal secondary : O → Prop)
    (effect cause : O)
    (createdEffect : effectOf effect cause)
    (ascent : ∀ x y, effectOf x y → leadsTo x y)
    (endOfSearch : principal cause)
    (subordination : ∀ x y, leadsTo x y → principal y → secondary x) :
    principal cause ∧ secondary effect := ⟨endOfSearch, subordination effect cause (ascent effect cause createdEffect) endOfSearch⟩

/-- II-II.180.5, co.. Aquinas sends the reader back to the rapture of Paul for the condition of abstraction required of exceptional vision during this life. -/
theorem pauls_rapture_marks_an_exception_to_ordinary_image_based_contemplation
    {E : Type}
    (seesEssence usesImages attendsToSenses : E → Prop)
    (episode : E)
    (vision : seesEssence episode)
    (absorption : ∀ e, seesEssence e → ¬ usesImages e)
    (mediation : ∀ e, attendsToSenses e → usesImages e) :
    ¬ attendsToSenses episode := Aquinas.RaptureAndKnowledge.vision_without_images_excludes_simultaneous_attention_to_sensed_objects seesEssence usesImages attendsToSenses episode vision absorption mediation

/-- II-II.180.6, co.. Aquinas uses the oblique motion of Dionysius for consideration moving among different things while preserving an element of uniformity. -/
theorem movement_in_thought_can_combine_variety_with_a_unifying_reference
    {A O : Type}
    (attendsTo : A → O → Prop)
    (holdsCommonReference : A → Prop)
    (movement : A)
    (first second : O)
    (diversity : first ≠ second)
    (begins : attendsTo movement first)
    (proceeds : attendsTo movement second)
    (continuity : holdsCommonReference movement) :
    ∃ a, holdsCommonReference a ∧ ∃ x y, x ≠ y ∧ attendsTo a x ∧ attendsTo a y := ⟨movement, continuity, first, second, diversity, begins, proceeds⟩

/-- II-II.180.7, co.. A congenial intellectual operation can delight in itself and the lover can also delight in the object attained through it. -/
theorem delight_in_the_object_and_delight_in_the_operation_have_distinct_grounds
    {E : Type}
    (fittingActivity reachesBeloved pleasantInExercise pleasantInObject : E → Prop)
    (contemplation : E)
    (operation : fittingActivity contemplation)
    (beloved : reachesBeloved contemplation)
    (activityRule : ∀ e, fittingActivity e → pleasantInExercise e)
    (objectRule : ∀ e, reachesBeloved e → pleasantInObject e) :
    pleasantInExercise contemplation ∧ pleasantInObject contemplation := ⟨activityRule contemplation operation, objectRule contemplation beloved⟩

/-- II-II.180.8, co.. Truth can remain unchanged during an interruption of a person’s attention, separating duration in the object and duration in a human act. -/
theorem the_endurance_of_a_contemplated_object_differs_from_continuity_of_attention
    {T : Type}
    (truthRemains attending : T → Prop)
    (first later : T)
    (initialTruth : truthRemains first)
    (laterTruth : truthRemains later)
    (attends : attending first)
    (interrupted : ¬ attending later) :
    (truthRemains first ∧ attending first) ∧ (truthRemains later ∧ ¬ attending later) := ⟨⟨initialTruth, attends⟩, laterTruth, interrupted⟩

end Aquinas.ContemplationAndItsActs
