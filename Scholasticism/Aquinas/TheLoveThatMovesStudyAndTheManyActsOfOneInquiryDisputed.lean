import Scholasticism.Aquinas.ContemplationAndItsActs
import Scholasticism.Aquinas.TheLivingSubjectItsActivitiesAndTheEndOfAMixedLifeDisputed

namespace Aquinas.TheLoveThatMovesStudyAndTheManyActsOfOneInquiryDisputed

/-- II-II.180.1, arg. 1. Aristotle gives truth as the end of contemplation. Aquinas asks whether that same truth can also be desired as a good. If a truth known by a particular person is loved and its attainment gives delight, identifying it as an object of intellect leaves the affective relations intact. -/
theorem the_truth_known_and_the_good_desired_can_be_one_object_under_two_descriptions
    {P T : Type}
    (knows loves enjoys : P → T → Prop)
    (person : P)
    (truth : T)
    (insight : knows person truth)
    (affection : loves person truth)
    (attainment : ∀ p t, knows p t → loves p t → enjoys p t) :
    ∃ t, knows person t ∧ loves person t ∧ enjoys person t := ⟨truth,insight,affection,attainment _ _ insight affection⟩

/-- II-II.180.1, ad 1. The reply construes the very truth sought as a desirable good. The inference turns on the object under distinct descriptions: true as known and good as desired and enjoyed. -/
theorem an_intelligible_truth_may_also_be_a_good_in_whose_attainment_the_person_delights
    {P T : Type}
    (knows loves enjoys : P → T → Prop)
    (person : P)
    (truth : T)
    (insight : knows person truth)
    (affection : loves person truth)
    (attainment : ∀ p t, knows p t → loves p t → enjoys p t) :
    ∃ t, knows person t ∧ loves person t ∧ enjoys person t := the_truth_known_and_the_good_desired_can_be_one_object_under_two_descriptions knows loves enjoys person truth insight affection attainment

/-- II-II.180.1, arg. 2. Gregory interprets Rachel by sight of a principle. Aquinas accepts an intellectual act of seeing and distinguishes what prompts it. Love for the object can explain why the knower begins to consider it, and delight can follow the sight. -/
theorem gregorys_rachel_can_represent_an_intellectual_vision_prompted_by_love
    {P T : Type}
    (loves studies enjoys : P → T → Prop)
    (contemplative : P)
    (principle : T)
    (affection : loves contemplative principle)
    (intention : ∀ p t, loves p t → studies p t)
    (delight : ∀ p t, loves p t → studies p t → enjoys p t) :
    studies contemplative principle ∧ enjoys contemplative principle := Aquinas.ContemplationAndItsActs.love_can_move_the_intellect_to_contemplate_and_delight_can_follow loves studies enjoys contemplative principle affection intention delight

/-- II-II.180.1, ad 2. In the reply love of the Creator kindles a desire to see. Holding the object fixed, the sequence from affection through intellectual attention to delight explicitly retains both powers. -/
theorem love_of_the_principle_can_motivate_the_act_by_which_that_principle_is_known
    {P T : Type}
    (loves studies enjoys : P → T → Prop)
    (contemplative : P)
    (principle : T)
    (affection : loves contemplative principle)
    (intention : ∀ p t, loves p t → studies p t)
    (delight : ∀ p t, loves p t → studies p t → enjoys p t) :
    studies contemplative principle ∧ enjoys contemplative principle := gregorys_rachel_can_represent_an_intellectual_vision_prompted_by_love loves studies enjoys contemplative principle affection intention delight

/-- II-II.180.1, arg. 3. The objection takes appetite to move outward action and concludes that contemplative rest excludes appetite. An instance of an inward intellectual act moved by appetite and accompanied by rest suffices to deny the unqualified inference. -/
theorem rest_from_outward_work_is_compatible_with_being_moved_to_intellectual_attention
    {E : Type}
    (movesToStudy attends movesLimbs : E → Prop)
    (occasion : E)
    (will : movesToStudy occasion)
    (effective : ∀ e, movesToStudy e → attends e)
    (repose : ¬ movesLimbs occasion) :
    attends occasion ∧ ¬ (∀ e, movesToStudy e → movesLimbs e) := ⟨effective _ will,fun general => repose (general _ will)⟩

/-- II-II.180.1, ad 3. Aquinas gives the will a wider power of moving than bodily action alone. A person can will to attend to a truth while remaining outwardly at rest. -/
theorem the_will_can_move_the_knowers_attention_without_moving_the_limbs_to_external_work
    {E : Type}
    (movesToStudy attends movesLimbs : E → Prop)
    (occasion : E)
    (will : movesToStudy occasion)
    (effective : ∀ e, movesToStudy e → attends e)
    (repose : ¬ movesLimbs occasion) :
    attends occasion ∧ ¬ (∀ e, movesToStudy e → movesLimbs e) := rest_from_outward_work_is_compatible_with_being_moved_to_intellectual_attention movesToStudy attends movesLimbs occasion will effective repose

/-- II-II.180.1, s. c.. Gregory describes both retaining the love of God and neighbor and fastening one’s desire on the Creator. A quiet period spent in contemplation can retain charity toward the neighbor although no outward service occurs on that occasion. The point concerns the persistence of love and does not dispense with any concrete duty. -/
theorem the_love_of_neighbor_can_remain_during_attention_to_the_creator
    {T : Type}
    (lovesNeighbor contemplates servesOutwardly : T → Prop)
    (prayer : T)
    (gregory : lovesNeighbor prayer ∧ contemplates prayer)
    (quiet : ¬ servesOutwardly prayer) :
    (∃ t, lovesNeighbor t ∧ contemplates t) ∧ ¬ (∀ t, lovesNeighbor t → servesOutwardly t) := ⟨⟨prayer,gregory⟩,fun h => quiet (h _ gregory.1)⟩

/-- II-II.180.2, arg. 1. Gregory’s charity and Paul’s account of the law in Romans 13 relate moral virtues to contemplative life. Aquinas distinguishes the moving cause from the identity of the final act. A person can already possess the motive while not currently exercising intellectual vision. -/
theorem a_virtue_can_move_someone_to_contemplate_without_being_identical_with_the_act_of_contemplation
    {T : Type}
    (moralDisposition presentVision : T → Prop)
    (preparation fruition : T)
    (ready : moralDisposition preparation ∧ ¬ presentVision preparation)
    (fulfilled : moralDisposition fruition ∧ presentVision fruition) :
    preparation ≠ fruition ∧ ¬ (∀ t, moralDisposition t ↔ presentVision t) := ⟨fun eq => ready.2 (eq ▸ fulfilled.2),fun h => ready.2 ((h _).1 ready.1)⟩

/-- II-II.180.2, ad 1. The reply treats an affective moving cause as disposing and perfecting its effect. A motive present at a preparatory time without the act refutes the equation between possessing the moral disposition and being presently occupied in contemplation. -/
theorem a_preparatory_disposition_can_be_present_before_the_act_it_prepares
    {T : Type}
    (moralDisposition presentVision : T → Prop)
    (preparation fruition : T)
    (ready : moralDisposition preparation ∧ ¬ presentVision preparation)
    (fulfilled : moralDisposition fruition ∧ presentVision fruition) :
    preparation ≠ fruition ∧ ¬ (∀ t, moralDisposition t ↔ presentVision t) := a_virtue_can_move_someone_to_contemplate_without_being_identical_with_the_act_of_contemplation moralDisposition presentVision preparation fruition ready fulfilled

/-- II-II.180.2, arg. 2. Matthew’s pure heart and the holiness and peace in Hebrews supply conditions of seeing God. Aquinas assigns inward disorder to the passions and outward conflict to the sphere of justice. The removal of a relevant impediment gives a preparatory role. -/
theorem purity_and_peace_remove_different_obstacles_to_the_attention_needed_for_contemplation
    {V : Type}
    (quiets removes prepares : V → Prop)
    (virtue : V)
    (discipline : quiets virtue)
    (link : ∀ v, quiets v → removes v)
    (preparation : ∀ v, removes v → prepares v) :
    prepares virtue := Aquinas.ContemplationAndItsActs.quieting_an_impediment_disposes_a_person_to_contemplation quiets removes prepares virtue discipline link preparation

/-- II-II.180.2, ad 2. Justice can remove occasions of disputes through abstention from injury, and moderation of passions can preserve the purity of reason. Once each is related to an impediment to attention, the shared consequence is preparation for contemplation. -/
theorem removing_disturbance_supplies_a_dispositive_role_in_contemplation
    {V : Type}
    (quiets removes prepares : V → Prop)
    (virtue : V)
    (discipline : quiets virtue)
    (link : ∀ v, quiets v → removes v)
    (preparation : ∀ v, removes v → prepares v) :
    prepares virtue := purity_and_peace_remove_different_obstacles_to_the_attention_needed_for_contemplation quiets removes prepares virtue discipline link preparation

/-- II-II.180.2, arg. 3. The objector compares the beauty of Rachel with the beauty attributed by Ambrose to temperance. Aquinas distinguishes the source in rational order and the contribution of a virtue checking passions that obscure it. The earlier treatment of temperance supplies two grounds for this latter attribution. -/
theorem ambroses_attribution_of_beauty_to_temperance_fits_the_prior_account_of_proportion_and_the_removal_of_disorder
    {A : Type}
    (proportionate averts byOrder byRemoval : A → Prop)
    (moderation : A)
    (ordered : proportionate moderation)
    (checking : averts moderation)
    (ruleOfOrder : ∀ a, proportionate a → byOrder a)
    (ruleOfRemoval : ∀ a, averts a → byRemoval a) :
    byOrder moderation ∧ byRemoval moderation := Aquinas.NaturalInclinationCompleteTemperanceAndThePrimaryPassionsOfModerationDisputed.proportion_and_the_removal_of_a_source_of_disorder_supply_two_grounds_for_associating_beauty_with_temperance proportionate averts byOrder byRemoval moderation ordered checking ruleOfOrder ruleOfRemoval

/-- II-II.180.2, ad 3. Aquinas locates the light of manifestation and the ordering of proportion in reason and explains how temperance participates by opposing disordered desire. This accounts for a common attribution of beauty without identifying temperance with intellectual vision. -/
theorem the_beauty_of_temperance_can_reflect_the_rational_order_it_preserves
    {A : Type}
    (proportionate averts byOrder byRemoval : A → Prop)
    (moderation : A)
    (ordered : proportionate moderation)
    (checking : averts moderation)
    (ruleOfOrder : ∀ a, proportionate a → byOrder a)
    (ruleOfRemoval : ∀ a, averts a → byRemoval a) :
    byOrder moderation ∧ byRemoval moderation := ambroses_attribution_of_beauty_to_temperance_fits_the_prior_account_of_proportion_and_the_removal_of_disorder proportionate averts byOrder byRemoval moderation ordered checking ruleOfOrder ruleOfRemoval

/-- II-II.180.2, s. c.. Gregory’s rest from outward action distinguishes exercising a moral virtue in an external deed from presently seeing truth. An outward discipline which eventually quiets disturbance can be preparatory to a distinct intellectual act. -/
theorem a_discipline_of_outward_action_can_prepare_the_contemplative_even_while_such_action_is_at_rest
    {A : Type}
    (disposes : A → A → Prop)
    (external : A → Prop)
    (discipline attention : A)
    (preparation : disposes discipline attention)
    (active : external discipline)
    (quiet : ¬ external attention) :
    disposes discipline attention ∧ discipline ≠ attention := ⟨preparation,fun eq => quiet (eq ▸ active)⟩

/-- II-II.180.3, arg. 1. Richard of St Victor distinguishes thought, meditation, and contemplation. Aquinas treats examining diverse materials and reasoning from principles as different stages of a human inquiry. Several genuine operations can accordingly be directed to one truth contemplated at the end. -/
theorem richards_distinction_between_thought_and_meditation_admits_one_truth_as_the_end_of_both
    {A T : Type}
    (prepares : A → T → Prop)
    (collection deduction : A)
    (truth : T)
    (examines : prepares collection truth)
    (reasons : prepares deduction truth)
    (distinct : collection ≠ deduction) :
    ∃ t, ∃ a b, a ≠ b ∧ prepares a t ∧ prepares b t := Aquinas.ContemplationAndItsActs.several_acts_of_inquiry_can_terminate_in_one_consideration_of_truth prepares collection deduction truth examines reasons distinct

/-- II-II.180.3, ad 1. The reply distinguishes thought collecting many signs, meditation occupied in inquiry, and contemplation considering the truth reached. Augustine’s broader use of thought and Aristotle’s broader use of consideration are also noted. The proof tracks Richard’s narrower meanings. -/
theorem two_human_preparations_for_one_truth_do_not_multiply_the_final_object
    {A T : Type}
    (prepares : A → T → Prop)
    (collection deduction : A)
    (truth : T)
    (examines : prepares collection truth)
    (reasons : prepares deduction truth)
    (distinct : collection ≠ deduction) :
    ∃ t, ∃ a b, a ≠ b ∧ prepares a t ∧ prepares b t := richards_distinction_between_thought_and_meditation_admits_one_truth_as_the_end_of_both prepares collection deduction truth examines reasons distinct

/-- II-II.180.3, arg. 2. The objection proposes speculation as a fourth act. The gloss on 2 Corinthians 3:18 derives the Latin term from a mirror. Aquinas relates what is known through a reflected likeness to an inference from an effect toward its cause. -/
theorem pauls_mirror_distinguishes_knowing_through_a_reflected_effect_from_direct_sight_of_its_source
    {P : Type}
    (seesLikeness knowsThroughEffect seesSource : P → Prop)
    (reader : P)
    (reflection : seesLikeness reader)
    (instruction : ∀ p, seesLikeness p → knowsThroughEffect p)
    (mediated : ¬ seesSource reader) :
    ∃ p, knowsThroughEffect p ∧ ¬ seesSource p := Aquinas.ModesOfPropheticKnowledge.a_representation_of_divine_knowledge_is_distinct_from_vision_of_the_divine_essence seesLikeness knowsThroughEffect seesSource reader reflection instruction mediated

/-- II-II.180.3, ad 2. The gloss of Augustine transmitted in Lombard’s Pauline commentary explicitly distinguishes a mirror from a watchtower. The reasoning through effects can be included under meditation: knowledge by a received likeness leaves direct vision an additional claim. -/
theorem reading_from_a_mirror_is_a_mediated_operation_ordered_to_knowledge_of_the_cause
    {P : Type}
    (seesLikeness knowsThroughEffect seesSource : P → Prop)
    (reader : P)
    (reflection : seesLikeness reader)
    (instruction : ∀ p, seesLikeness p → knowsThroughEffect p)
    (mediated : ¬ seesSource reader) :
    ∃ p, knowsThroughEffect p ∧ ¬ seesSource p := pauls_mirror_distinguishes_knowing_through_a_reflected_effect_from_direct_sight_of_its_source seesLikeness knowsThroughEffect seesSource reader reflection instruction mediated

/-- II-II.180.3, arg. 3. Bernard calls wonder at majesty a highest contemplation and Damascene classifies wonder under fear. Aquinas places the wonder among the affections which follow contemplation of something surpassing us. The consequence and the prior intellectual act can thus be distinguished. -/
theorem wonder_can_follow_the_apprehension_of_a_truth_whose_full_measurable_scope_exceeds_the_knower
    {E : Type}
    (grasps exceeds wonders : E → Prop)
    (majesty : E)
    (encounter : grasps majesty ∧ exceeds majesty)
    (response : ∀ e, grasps e → exceeds e → wonders e) :
    ∃ e, grasps e ∧ exceeds e ∧ wonders e := ⟨majesty,encounter.1,encounter.2,response _ encounter.1 encounter.2⟩

/-- II-II.180.3, ad 3. The reply locates wonder after the apprehension of something beyond the person’s measure. It explains the affective result without adding a second proper object to the principal act of contemplation. -/
theorem admiration_is_an_affective_response_to_what_the_knower_has_apprehended
    {E : Type}
    (grasps exceeds wonders : E → Prop)
    (majesty : E)
    (encounter : grasps majesty ∧ exceeds majesty)
    (response : ∀ e, grasps e → exceeds e → wonders e) :
    ∃ e, grasps e ∧ exceeds e ∧ wonders e := wonder_can_follow_the_apprehension_of_a_truth_whose_full_measurable_scope_exceeds_the_knower grasps exceeds wonders majesty encounter response

/-- II-II.180.3, arg. 4. Mary sits at the Lord’s feet and hears. Aquinas distinguishes receiving a spoken teaching from reading one transmitted in writing and from the learner’s own work of reasoning. Two distinct modes of receiving can relate to one truth. -/
theorem marys_hearing_and_a_readers_study_can_receive_an_instruction_through_different_means
    {A T : Type}
    (prepares : A → T → Prop)
    (hearing reading : A)
    (lesson : T)
    (voice : prepares hearing lesson)
    (written : prepares reading lesson)
    (modes : hearing ≠ reading) :
    ∃ t, ∃ a b, a ≠ b ∧ prepares a t ∧ prepares b t := Aquinas.ContemplationAndItsActs.several_acts_of_inquiry_can_terminate_in_one_consideration_of_truth prepares hearing reading lesson voice written modes

/-- II-II.180.3, ad 4. The reply distinguishes what is received from God in prayer, from another person by hearing or reading, and what a person investigates through meditation. The model isolates the two human means of transmission and their common end. -/
theorem the_same_teaching_can_be_received_by_voice_or_in_writing_before_the_learners_own_meditation
    {A T : Type}
    (prepares : A → T → Prop)
    (hearing reading : A)
    (lesson : T)
    (voice : prepares hearing lesson)
    (written : prepares reading lesson)
    (modes : hearing ≠ reading) :
    ∃ t, ∃ a b, a ≠ b ∧ prepares a t ∧ prepares b t := marys_hearing_and_a_readers_study_can_receive_an_instruction_through_different_means prepares hearing reading lesson voice written modes

/-- II-II.180.3, s. c.. The counter argues from the operation principally intended to the unity of the name of the life. If all stages of the inquiry are pursued for the same end, distinct instances of reading and reasoning do not generate distinct principal ends. The agreement about the end is explicit. -/
theorem the_many_steps_of_one_inquiry_need_not_supply_many_principal_ends
    {A E : Type}
    (endOf : A → E)
    (stages : A → Prop)
    (reading reasoning : A)
    (truth : E)
    (first : stages reading)
    (second : stages reasoning)
    (one : ∀ a, stages a → endOf a = truth) :
    endOf reading = endOf reasoning := (one _ first).trans (one _ second).symm

end Aquinas.TheLoveThatMovesStudyAndTheManyActsOfOneInquiryDisputed
