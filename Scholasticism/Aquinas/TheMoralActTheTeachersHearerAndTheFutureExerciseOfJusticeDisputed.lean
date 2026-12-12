import Scholasticism.Aquinas.TheActiveLife
import Scholasticism.Lombard.CardinalVirtuesAndFearArguments
import Scholasticism.Aquinas.TheDelightOfTheWayfarerAndTheCharityThatEnduresDisputed

namespace Aquinas.TheMoralActTheTeachersHearerAndTheFutureExerciseOfJusticeDisputed

/-- II-II.181.1, arg. 1. Gregory names feeding the hungry and directing each one’s care to what is needed. The objector therefore confines active life to relations of justice. Aquinas reads these as principal instances. Another moral act can be directed to good action without having a neighbor as its immediate object. -/
theorem gregorys_works_of_justice_can_be_principal_examples_without_exhausting_the_moral_acts_of_active_life
    {A : Type}
    (moral active directlyOther : A → Prop)
    (alms moderation : A)
    (justice : moral alms ∧ directlyOther alms)
    (temperance : moral moderation ∧ ¬ directlyOther moderation)
    (ruleOfWork : ∀ a, moral a → active a) :
    active alms ∧ active moderation ∧ ¬ (∀ a, active a → directlyOther a) := ⟨ruleOfWork _ justice.1,ruleOfWork _ temperance.1,fun h => temperance.2 (h _ (ruleOfWork _ temperance.1))⟩

/-- II-II.181.1, ad 1. The reply grants justice priority among moral virtues and its orientation to another. Priority among examples does not entail that every active work must concern another in the same way. Aquinas’s broader rule concerns the purpose of good action. -/
theorem primary_examples_of_neighbor_directed_justice_do_not_define_the_whole_scope_of_active_work
    {A : Type}
    (moral active directlyOther : A → Prop)
    (alms moderation : A)
    (justice : moral alms ∧ directlyOther alms)
    (temperance : moral moderation ∧ ¬ directlyOther moderation)
    (ruleOfWork : ∀ a, moral a → active a) :
    active alms ∧ active moderation ∧ ¬ (∀ a, active a → directlyOther a) := gregorys_works_of_justice_can_be_principal_examples_without_exhausting_the_moral_acts_of_active_life moral active directlyOther alms moderation justice temperance ruleOfWork

/-- II-II.181.1, arg. 2. Gregory reads Leah as occupied in work and fruitful in leading others by word or example. The fact that the neighbor gains an example can apply to a moral virtue besides the virtue directly concerned with another person. The action and its exemplary effect must be distinguished. -/
theorem a_virtuous_action_can_benefit_a_neighbor_as_an_example_even_when_its_immediate_object_is_elsewhere
    {A P : Type}
    (exemplifies : A → P → Prop)
    (directsOther : A → Prop)
    (observes learns : P → A → Prop)
    (actOfVirtue : A)
    (neighbor : P)
    (modelAct : exemplifies actOfVirtue neighbor)
    (imitation : ∀ a p, exemplifies a p → observes p a → learns p a)
    (witness : observes neighbor actOfVirtue)
    (immediate : ¬ directsOther actOfVirtue) :
    learns neighbor actOfVirtue ∧ ¬ directsOther actOfVirtue := ⟨imitation _ _ modelAct witness,immediate⟩

/-- II-II.181.1, ad 2. The reply adduces the example provided by an act of any moral virtue. Another person’s benefit from witnessing an act need not be the object immediately regulated by that virtue. -/
theorem an_act_of_temperance_can_direct_another_by_example_without_becoming_an_act_of_distributive_justice
    {A P : Type}
    (exemplifies : A → P → Prop)
    (directsOther : A → Prop)
    (observes learns : P → A → Prop)
    (actOfVirtue : A)
    (neighbor : P)
    (modelAct : exemplifies actOfVirtue neighbor)
    (imitation : ∀ a p, exemplifies a p → observes p a → learns p a)
    (witness : observes neighbor actOfVirtue)
    (immediate : ¬ directsOther actOfVirtue) :
    learns neighbor actOfVirtue ∧ ¬ directsOther actOfVirtue := a_virtuous_action_can_benefit_a_neighbor_as_an_example_even_when_its_immediate_object_is_elsewhere exemplifies directsOther observes learns actOfVirtue neighbor modelAct imitation witness immediate

/-- II-II.181.1, arg. 3. The objection uses the preparatory relation between moral virtue and contemplation to exclude moral acts from the active life. Aquinas distinguishes a work’s immediate character from the further end for which the person undertakes it. The same work may be active and prepare a knower. -/
theorem an_active_work_can_prepare_for_contemplation_without_losing_its_own_kind_of_immediate_effect
    {A : Type}
    (active quiets removes prepares : A → Prop)
    (work : A)
    (deed : active work)
    (discipline : quiets work)
    (obstacle : ∀ a, quiets a → removes a)
    (readiness : ∀ a, removes a → prepares a) :
    active work ∧ prepares work := ⟨deed,Aquinas.TheLoveThatMovesStudyAndTheManyActsOfOneInquiryDisputed.removing_disturbance_supplies_a_dispositive_role_in_contemplation quiets removes prepares work discipline obstacle readiness⟩

/-- II-II.181.1, ad 3. The reply distinguishes works chosen as goods in themselves from the same kind of works employed in preparation for contemplative rest. The conditional proof retains the active character of the work while adding its role through removal of an obstacle. -/
theorem moral_works_can_be_active_in_themselves_and_preparatory_in_relation_to_the_contemplative_end
    {A : Type}
    (active quiets removes prepares : A → Prop)
    (work : A)
    (deed : active work)
    (discipline : quiets work)
    (obstacle : ∀ a, quiets a → removes a)
    (readiness : ∀ a, removes a → prepares a) :
    active work ∧ prepares work := an_active_work_can_prepare_for_contemplation_without_losing_its_own_kind_of_immediate_effect active quiets removes prepares work deed discipline obstacle readiness

/-- II-II.181.1, s. c.. Isidore describes the exercise of good action as removing faults obstructing contemplative sight. Purification can therefore have both an active beginning and a further contemplative purpose. The conclusion concerns the stated path through particular obstacles. -/
theorem isidores_prior_exercise_of_good_work_supplies_a_preparation_for_a_purified_act_of_seeing
    {A : Type}
    (active quiets removes prepares : A → Prop)
    (discipline : A)
    (beginning : active discipline)
    (restraint : quiets discipline)
    (obstacles : ∀ a, quiets a → removes a)
    (order : ∀ a, removes a → prepares a) :
    active discipline ∧ prepares discipline := an_active_work_can_prepare_for_contemplation_without_losing_its_own_kind_of_immediate_effect active quiets removes prepares discipline beginning restraint obstacles order

/-- II-II.181.2, arg. 1. The objection divides cognition and appetite by faculty. Aquinas divides lives by the end to which an operation is ordered. A judgment concerning action can therefore be cognitive in its faculty and practical in its end. -/
theorem a_cognitive_judgment_can_belong_to_active_life_through_its_practical_end
    {C A : Type}
    (directs : C → A → Prop)
    (outward : A → Prop)
    (practical : C → Prop)
    (counsel : C)
    (deed : A)
    (guidance : directs counsel deed)
    (work : outward deed)
    (ruleOfEnd : ∀ c a, directs c a → outward a → practical c) :
    practical counsel := Aquinas.TheActiveLife.right_practical_counsel_takes_its_classification_from_the_action_it_directs directs outward practical counsel deed guidance work ruleOfEnd

/-- II-II.181.2, ad 1. The reply identifies the appetitive action directed by prudent cognition as its end. This distinguishes willing to know in order to choose a deed from intellectual consideration sought for the truth contemplated. -/
theorem prudences_membership_in_the_active_life_follows_the_end_of_its_directive_judgment
    {C A : Type}
    (directs : C → A → Prop)
    (outward : A → Prop)
    (practical : C → Prop)
    (counsel : C)
    (deed : A)
    (guidance : directs counsel deed)
    (work : outward deed)
    (ruleOfEnd : ∀ c a, directs c a → outward a → practical c) :
    practical counsel := a_cognitive_judgment_can_belong_to_active_life_through_its_practical_end directs outward practical counsel deed guidance work ruleOfEnd

/-- II-II.181.2, arg. 2. Gregory’s Leah figures the distraction of active work from contemplation. Aquinas distinguishes decreased attention to separated intelligibles from clearer practical judgment acquired by experience. Opposite changes can occur in different abilities in the same person. -/
theorem leahs_dim_eyes_do_not_imply_poor_judgment_in_the_practical_matter_at_hand
    {C : Type}
    (clearer lessClear : C → Prop)
    (practicalMatters separatedTruths : C)
    (work : clearer practicalMatters ∧ lessClear separatedTruths)
    (sameRespect : ∀ c, clearer c → ¬ lessClear c) :
    practicalMatters ≠ separatedTruths ∧ ¬ (∀ c, lessClear c) := ⟨fun eq => sameRespect _ work.1 (eq ▸ work.2),fun general => sameRespect _ work.1 (general _)⟩

/-- II-II.181.2, ad 2. The reply identifies experience and the mind’s focused attention to practical matters as routes to discernment in action. The formal reading distinguishes the two objects to which a statement about greater or lesser clarity can apply. -/
theorem practical_experience_and_distraction_from_other_matters_can_change_two_different_judgments
    {C : Type}
    (clearer lessClear : C → Prop)
    (practicalMatters separatedTruths : C)
    (work : clearer practicalMatters ∧ lessClear separatedTruths)
    (sameRespect : ∀ c, clearer c → ¬ lessClear c) :
    practicalMatters ≠ separatedTruths ∧ ¬ (∀ c, lessClear c) := leahs_dim_eyes_do_not_imply_poor_judgment_in_the_practical_matter_at_hand clearer lessClear practicalMatters separatedTruths work sameRespect

/-- II-II.181.2, arg. 3. The objector equates prudence’s position among virtues with Augustine’s mixed life. Aquinas calls prudence intellectual in subject and moral in matter. Augustine’s middle is temporal alternation between outward work and contemplation. A practical judgment can be intellectual without any such alternation. -/
theorem prudence_can_be_midway_by_subject_and_matter_without_defining_a_third_pattern_of_life
    {E : Type}
    (intellectualSubject practicalMatter alternates : E → Prop)
    (counsel : E)
    (prudence : intellectualSubject counsel ∧ practicalMatter counsel)
    (oneOperation : ¬ alternates counsel) :
    ¬ (∀ e, intellectualSubject e → practicalMatter e → alternates e) := fun h => oneOperation (h _ prudence.1 prudence.2)

/-- II-II.181.2, ad 3. The reply distinguishes the power in which a virtue inheres from the object on which it works and from a person’s whole course of activity. Holding the first two fixed says nothing by itself about a temporal mixture in the third. -/
theorem the_mixed_pattern_of_activities_is_distinct_from_the_practical_intellects_two_descriptions
    {E : Type}
    (intellectualSubject practicalMatter alternates : E → Prop)
    (counsel : E)
    (prudence : intellectualSubject counsel ∧ practicalMatter counsel)
    (oneOperation : ¬ alternates counsel) :
    ¬ (∀ e, intellectualSubject e → practicalMatter e → alternates e) := prudence_can_be_midway_by_subject_and_matter_without_defining_a_third_pattern_of_life intellectualSubject practicalMatter alternates counsel prudence oneOperation

/-- II-II.181.2, s. c.. Aristotle distinguishes practical wisdom and the moral virtues from contemplation in the strict sense. Aquinas interprets the cognitive act by the deed that gives it its end. The deduction applies the previously established rule for practical counsel. -/
theorem aristotles_assignment_of_prudence_to_active_happiness_uses_the_work_prudence_directs
    {C A : Type}
    (directs : C → A → Prop)
    (outward : A → Prop)
    (active : C → Prop)
    (judgmentAct : C)
    (work : A)
    (guide : directs judgmentAct work)
    (practicalWork : outward work)
    (endRule : ∀ c a, directs c a → outward a → active c) :
    active judgmentAct := a_cognitive_judgment_can_belong_to_active_life_through_its_practical_end directs outward active judgmentAct work guide practicalWork endRule

/-- II-II.181.3, arg. 1. Gregory describes a contemplative communicating a heavenly good to others. Aquinas distinguishes what the interior concept concerns from the person addressed in speech. The same instruction can therefore have contemplative matter and an outwardly addressed learner. -/
theorem a_truth_the_teacher_has_contemplated_can_become_the_subject_of_an_audible_instruction_to_another
    {S T H : Type}
    (expresses : S → T → Prop)
    (addresses : S → H → Prop)
    (contemplated : T → Prop)
    (teaching : S)
    (truth : T)
    (hearer : H)
    (matter : expresses teaching truth)
    (study : contemplated truth)
    (audience : addresses teaching hearer) :
    (∃ t, expresses teaching t ∧ contemplated t) ∧ (∃ h, addresses teaching h) := Aquinas.TheActiveLife.teaching_can_have_a_contemplative_subject_and_an_active_addressee expresses addresses contemplated teaching truth hearer matter study audience

/-- II-II.181.3, ad 1. The reply restricts Gregory’s passage to the matter of teaching insofar as it is considered and loved. Its utterance to another person contributes the second object considered in the body. -/
theorem gregorys_teacher_can_deliver_to_a_listener_a_truth_already_contemplated
    {S T H : Type}
    (expresses : S → T → Prop)
    (addresses : S → H → Prop)
    (contemplated : T → Prop)
    (teaching : S)
    (truth : T)
    (hearer : H)
    (matter : expresses teaching truth)
    (study : contemplated truth)
    (audience : addresses teaching hearer) :
    (∃ t, expresses teaching t ∧ contemplated t) ∧ (∃ h, addresses teaching h) := a_truth_the_teacher_has_contemplated_can_become_the_subject_of_an_audible_instruction_to_another expresses addresses contemplated teaching truth hearer matter study audience

/-- II-II.181.3, arg. 2. Aristotle calls the ability to teach a sign of knowledge. Aquinas relates the teacher’s habit and action by their common intelligible content and distinguishes expression directed to a learner. The learner’s understanding can depend on this further communication. -/
theorem the_knowledge_expressed_by_a_teacher_and_the_understanding_sought_in_the_learner_are_distinct_relations
    {P C : Type}
    (knows : P → C → Prop)
    (addresses : P → P → Prop)
    (teacher learner : P)
    (truth : C)
    (knowledge : knows teacher truth)
    (learnerReady : ¬ knows learner truth)
    (communication : addresses teacher learner) :
    teacher ≠ learner ∧ (∃ p, addresses teacher p ∧ ¬ knows p truth) := ⟨fun eq => learnerReady (eq ▸ knowledge),⟨learner,communication,learnerReady⟩⟩

/-- II-II.181.3, ad 2. The reply narrows the argument from the habit of wisdom to the inwardly conceived matter and adds expression in words for the learner. Sharing an object of knowledge does not identify the teacher with the person still being brought to understand it. -/
theorem a_teacher_may_know_the_matter_which_a_learner_has_yet_to_understand
    {P C : Type}
    (knows : P → C → Prop)
    (addresses : P → P → Prop)
    (teacher learner : P)
    (truth : C)
    (knowledge : knows teacher truth)
    (learnerReady : ¬ knows learner truth)
    (communication : addresses teacher learner) :
    teacher ≠ learner ∧ (∃ p, addresses teacher p ∧ ¬ knows p truth) := the_knowledge_expressed_by_a_teacher_and_the_understanding_sought_in_the_learner_are_distinct_relations knows addresses teacher learner truth knowledge learnerReady communication

/-- II-II.181.3, arg. 3. The objector treats making truth known to another as analogous to praying for another. Aquinas distinguishes the beneficiary of the prayer from its addressee, God. The learner, by contrast, is also the immediate addressee of the outward teaching. -/
theorem a_prayer_for_a_person_and_a_lesson_given_to_that_person_have_different_addressees
    {A P : Type}
    (benefits addresses : A → P → Prop)
    (prayer lesson : A)
    (neighbor : P)
    (intercession : benefits prayer neighbor ∧ ¬ addresses prayer neighbor)
    (teaching : benefits lesson neighbor ∧ addresses lesson neighbor) :
    prayer ≠ lesson ∧ ¬ (∀ a, benefits a neighbor → addresses a neighbor) := ⟨fun eq => intercession.2 (eq ▸ teaching.2),fun h => intercession.2 (h _ intercession.1)⟩

/-- II-II.181.3, ad 3. The reply notes the lack of an outward act addressed to the beneficiary as such in a prayer offered to God. A shared beneficiary therefore does not establish the same relation of outward communication. -/
theorem intercession_and_teaching_can_have_one_beneficiary_while_differing_in_outward_communication
    {A P : Type}
    (benefits addresses : A → P → Prop)
    (prayer lesson : A)
    (neighbor : P)
    (intercession : benefits prayer neighbor ∧ ¬ addresses prayer neighbor)
    (teaching : benefits lesson neighbor ∧ addresses lesson neighbor) :
    prayer ≠ lesson ∧ ¬ (∀ a, benefits a neighbor → addresses a neighbor) := a_prayer_for_a_person_and_a_lesson_given_to_that_person_have_different_addressees benefits addresses prayer lesson neighbor intercession teaching

/-- II-II.181.3, s. c.. Gregory lists giving bread to the hungry and teaching wisdom to someone who lacks it. The external act and its recipient supply the common feature. The proof preserves the difference between the material benefit and its intellectual counterpart. -/
theorem feeding_and_teaching_can_be_grouped_under_service_to_a_recipient_with_a_need
    {A P : Type}
    (serves : A → P → Prop)
    (active : A → Prop)
    (meal lesson : A)
    (hungry learner : P)
    (food : serves meal hungry)
    (wisdom : serves lesson learner)
    (service : ∀ a p, serves a p → active a) :
    active meal ∧ active lesson := ⟨service _ _ food,service _ _ wisdom⟩

/-- II-II.181.4, arg. 1. The objection quotes Augustine, On the Trinity XIV.9.12, for the persistence of the moral virtues. Lombard III.33 c.3 quotes the same passage on justice submitting to God even when there is no misery to relieve. Persistence of justice does not imply unending almsgiving. -/
theorem augustines_persistence_of_justice_after_misery_ceases_distinguishes_the_virtue_from_its_current_task
    {T : Type}
    (glory : T)
    (misery givesRelief subjectToGod just : T → Prop)
    (blessed : ¬ misery glory)
    (relief : ∀ s, givesRelief s → misery s)
    (order : subjectToGod glory)
    (justice : ∀ s, subjectToGod s → just s) :
    just glory ∧ ¬ givesRelief glory := Lombard.the_cessation_of_misery_ends_almsgiving_without_ending_justice glory misery givesRelief subjectToGod just blessed relief order justice

/-- II-II.181.4, ad 1. Aquinas refers to the acts of the virtues in relation to the end instead of their earlier activities regarding the means. Augustine’s case of justice, also preserved by Lombard, supplies a definite example. The formal conclusion is conditional on the absence of misery and the retained right ordering. -/
theorem enduring_justice_and_the_cessation_of_the_earlier_work_of_relief_are_compatible_in_the_same_state
    {T : Type}
    (glory : T)
    (misery givesRelief subjectToGod just : T → Prop)
    (blessed : ¬ misery glory)
    (relief : ∀ s, givesRelief s → misery s)
    (order : subjectToGod glory)
    (justice : ∀ s, subjectToGod s → just s) :
    just glory ∧ ¬ givesRelief glory := augustines_persistence_of_justice_after_misery_ceases_distinguishes_the_virtue_from_its_current_task glory misery givesRelief subjectToGod just blessed relief order justice

/-- II-II.181.4, arg. 2. The objector appeals to angelic hierarchy and human likeness to angels. Aquinas distinguishes a communication concerning a ministry from the vision of God already enjoyed. The subject of the instruction is a necessary index of the argument. -/
theorem angelic_instruction_in_a_particular_ministry_does_not_require_one_angel_to_give_another_the_vision_of_god
    {C : Type}
    (alreadyKnown taughtForNeed : C → Prop)
    (divineVision ministry : C)
    (vision : alreadyKnown divineVision)
    (particular : taughtForNeed ministry)
    (ignorance : ∀ c, taughtForNeed c → ¬ alreadyKnown c) :
    divineVision ≠ ministry ∧ ¬ taughtForNeed divineVision := ⟨fun eq => ignorance _ particular (eq ▸ vision),fun h => ignorance _ h vision⟩

/-- II-II.181.4, ad 2. The reply reads Jeremiah 31 on universal knowledge of God alongside revelation of particular ministries. The activity of teaching the latter can coexist with shared vision. The further prediction about human participation in ministering to lower creation needs distinct premises. -/
theorem the_contents_of_angelic_ministerial_instruction_need_not_include_what_all_see_directly
    {C : Type}
    (alreadyKnown taughtForNeed : C → Prop)
    (divineVision ministry : C)
    (vision : alreadyKnown divineVision)
    (particular : taughtForNeed ministry)
    (ignorance : ∀ c, taughtForNeed c → ¬ alreadyKnown c) :
    divineVision ≠ ministry ∧ ¬ taughtForNeed divineVision := angelic_instruction_in_a_particular_ministry_does_not_require_one_angel_to_give_another_the_vision_of_god alreadyKnown taughtForNeed divineVision ministry vision particular ignorance

/-- II-II.181.4, arg. 3. Gregory says human beings can remain at work longer than they can sustain intense contemplation. Aquinas grounds this in a present impediment on attention. The relative durations in that state cannot be transferred to a future state without a premise preserving the same conditions. -/
theorem relative_duration_of_present_work_and_contemplation_does_not_settle_which_mode_can_endure_after_this_life
    {S : Type}
    (longerWork burden : S → Prop)
    (present completed : S)
    (experience : longerWork present ∧ burden present)
    (glory : ¬ burden completed)
    (dependence : ∀ s, longerWork s → burden s) :
    longerWork present ∧ ¬ longerWork completed := ⟨experience.1,fun h => glory (dependence _ h)⟩

/-- II-II.181.4, ad 3. The reply attributes the relatively short span of intense contemplation to the present body and the weakness of attention. A contrast tied to one state does not establish an ordering across states. -/
theorem the_present_obstacle_to_continuous_contemplation_cannot_supply_the_same_comparison_where_it_is_absent
    {S : Type}
    (longerWork burden : S → Prop)
    (present completed : S)
    (experience : longerWork present ∧ burden present)
    (glory : ¬ burden completed)
    (dependence : ∀ s, longerWork s → burden s) :
    longerWork present ∧ ¬ longerWork completed := relative_duration_of_present_work_and_contemplation_does_not_settle_which_mode_can_endure_after_this_life longerWork burden present completed experience glory dependence

/-- II-II.181.4, s. c.. Gregory distinguishes active life’s present occupations from contemplation perfected hereafter. The result applies to a specific kind of work whose performance presupposes an unresolved need. Aquinas allows that an outward act itself might be ordered to the fulfilled contemplation. -/
theorem gregorys_cessation_of_active_service_is_intelligible_for_a_ministry_which_requires_an_unmet_need
    {T : Type}
    (need service : T → Prop)
    (fulfilled : T)
    (completion : ¬ need fulfilled)
    (requiresNeed : ∀ t, service t → need t) :
    ¬ service fulfilled := Aquinas.TheActiveLife.ministry_to_a_remediable_need_ceases_where_that_need_has_ceased need service fulfilled completion requiresNeed

end Aquinas.TheMoralActTheTeachersHearerAndTheFutureExerciseOfJusticeDisputed
