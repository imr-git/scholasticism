theory The_Love_That_Moves_Study_And_The_Many_Acts_Of_One_Inquiry_Disputed
  imports Contemplation_And_Its_Acts The_Living_Subject_Its_Activities_And_The_End_Of_A_Mixed_Life_Disputed
begin

lemma the_truth_known_and_the_good_desired_can_be_one_object_under_two_descriptions:
  fixes knows loves enjoys :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'p"
    and truth :: "'t"
  assumes "knows person truth"
    "loves person truth"
    "\<forall> p t. knows p t \<longrightarrow> loves p t \<longrightarrow> enjoys p t"
  shows "\<exists> t. knows person t \<and> loves person t \<and> enjoys person t"
  using assms by blast

lemma an_intelligible_truth_may_also_be_a_good_in_whose_attainment_the_person_delights:
  fixes knows loves enjoys :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and person :: "'p"
    and truth :: "'t"
  assumes "knows person truth"
    "loves person truth"
    "\<forall> p t. knows p t \<longrightarrow> loves p t \<longrightarrow> enjoys p t"
  shows "\<exists> t. knows person t \<and> loves person t \<and> enjoys person t"
  by (rule the_truth_known_and_the_good_desired_can_be_one_object_under_two_descriptions[where knows=knows and loves=loves and enjoys=enjoys and person=person and truth=truth, OF assms])

lemma gregorys_rachel_can_represent_an_intellectual_vision_prompted_by_love:
  fixes loves studies enjoys :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and contemplative :: "'p"
    and principle :: "'t"
  assumes "loves contemplative principle"
    "\<forall> p t. loves p t \<longrightarrow> studies p t"
    "\<forall> p t. loves p t \<longrightarrow> studies p t \<longrightarrow> enjoys p t"
  shows "studies contemplative principle \<and> enjoys contemplative principle"
  by (rule love_can_move_the_intellect_to_contemplate_and_delight_can_follow[where loves=loves and studies=studies and delightsIn=enjoys and person=contemplative and truth=principle, OF assms])

lemma love_of_the_principle_can_motivate_the_act_by_which_that_principle_is_known:
  fixes loves studies enjoys :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and contemplative :: "'p"
    and principle :: "'t"
  assumes "loves contemplative principle"
    "\<forall> p t. loves p t \<longrightarrow> studies p t"
    "\<forall> p t. loves p t \<longrightarrow> studies p t \<longrightarrow> enjoys p t"
  shows "studies contemplative principle \<and> enjoys contemplative principle"
  by (rule gregorys_rachel_can_represent_an_intellectual_vision_prompted_by_love[where loves=loves and studies=studies and enjoys=enjoys and contemplative=contemplative and principle=principle, OF assms])

lemma rest_from_outward_work_is_compatible_with_being_moved_to_intellectual_attention:
  fixes movesToStudy attends movesLimbs :: "'e \<Rightarrow> bool"
    and occasion :: "'e"
  assumes "movesToStudy occasion"
    "\<forall> e. movesToStudy e \<longrightarrow> attends e"
    "\<not> movesLimbs occasion"
  shows "attends occasion \<and> \<not> (\<forall> e. movesToStudy e \<longrightarrow> movesLimbs e)"
  using assms by blast

lemma the_will_can_move_the_knowers_attention_without_moving_the_limbs_to_external_work:
  fixes movesToStudy attends movesLimbs :: "'e \<Rightarrow> bool"
    and occasion :: "'e"
  assumes "movesToStudy occasion"
    "\<forall> e. movesToStudy e \<longrightarrow> attends e"
    "\<not> movesLimbs occasion"
  shows "attends occasion \<and> \<not> (\<forall> e. movesToStudy e \<longrightarrow> movesLimbs e)"
  by (rule rest_from_outward_work_is_compatible_with_being_moved_to_intellectual_attention[where movesToStudy=movesToStudy and attends=attends and movesLimbs=movesLimbs and occasion=occasion, OF assms])

lemma the_love_of_neighbor_can_remain_during_attention_to_the_creator:
  fixes lovesNeighbor contemplates servesOutwardly :: "'t \<Rightarrow> bool"
    and prayer :: "'t"
  assumes "lovesNeighbor prayer \<and> contemplates prayer"
    "\<not> servesOutwardly prayer"
  shows "(\<exists> t. lovesNeighbor t \<and> contemplates t) \<and> \<not> (\<forall> t. lovesNeighbor t \<longrightarrow> servesOutwardly t)"
  using assms by blast

lemma a_virtue_can_move_someone_to_contemplate_without_being_identical_with_the_act_of_contemplation:
  fixes moralDisposition presentVision :: "'t \<Rightarrow> bool"
    and preparation fruition :: "'t"
  assumes "moralDisposition preparation \<and> \<not> presentVision preparation"
    "moralDisposition fruition \<and> presentVision fruition"
  shows "preparation \<noteq> fruition \<and> \<not> (\<forall> t. moralDisposition t \<longleftrightarrow> presentVision t)"
  using assms by metis

lemma a_preparatory_disposition_can_be_present_before_the_act_it_prepares:
  fixes moralDisposition presentVision :: "'t \<Rightarrow> bool"
    and preparation fruition :: "'t"
  assumes "moralDisposition preparation \<and> \<not> presentVision preparation"
    "moralDisposition fruition \<and> presentVision fruition"
  shows "preparation \<noteq> fruition \<and> \<not> (\<forall> t. moralDisposition t \<longleftrightarrow> presentVision t)"
  by (rule a_virtue_can_move_someone_to_contemplate_without_being_identical_with_the_act_of_contemplation[where moralDisposition=moralDisposition and presentVision=presentVision and preparation=preparation and fruition=fruition, OF assms])

lemma purity_and_peace_remove_different_obstacles_to_the_attention_needed_for_contemplation:
  fixes quiets removes prepares :: "'v \<Rightarrow> bool"
    and virtue :: "'v"
  assumes "quiets virtue"
    "\<forall> v. quiets v \<longrightarrow> removes v"
    "\<forall> v. removes v \<longrightarrow> prepares v"
  shows "prepares virtue"
  by (rule quieting_an_impediment_disposes_a_person_to_contemplation[where restrainsDisturbance=quiets and removesImpediment=removes and disposesToContemplation=prepares and virtue=virtue, OF assms])

lemma removing_disturbance_supplies_a_dispositive_role_in_contemplation:
  fixes quiets removes prepares :: "'v \<Rightarrow> bool"
    and virtue :: "'v"
  assumes "quiets virtue"
    "\<forall> v. quiets v \<longrightarrow> removes v"
    "\<forall> v. removes v \<longrightarrow> prepares v"
  shows "prepares virtue"
  by (rule purity_and_peace_remove_different_obstacles_to_the_attention_needed_for_contemplation[where quiets=quiets and removes=removes and prepares=prepares and virtue=virtue, OF assms])

lemma ambroses_attribution_of_beauty_to_temperance_fits_the_prior_account_of_proportion_and_the_removal_of_disorder:
  fixes proportionate averts byOrder byRemoval :: "'a \<Rightarrow> bool"
    and moderation :: "'a"
  assumes "proportionate moderation"
    "averts moderation"
    "\<forall> a. proportionate a \<longrightarrow> byOrder a"
    "\<forall> a. averts a \<longrightarrow> byRemoval a"
  shows "byOrder moderation \<and> byRemoval moderation"
  by (rule proportion_and_the_removal_of_a_source_of_disorder_supply_two_grounds_for_associating_beauty_with_temperance[where proportionate=proportionate and avertsDeformity=averts and beautifulByOrder=byOrder and beautifulByRemoval=byRemoval and act=moderation, OF assms])

lemma the_beauty_of_temperance_can_reflect_the_rational_order_it_preserves:
  fixes proportionate averts byOrder byRemoval :: "'a \<Rightarrow> bool"
    and moderation :: "'a"
  assumes "proportionate moderation"
    "averts moderation"
    "\<forall> a. proportionate a \<longrightarrow> byOrder a"
    "\<forall> a. averts a \<longrightarrow> byRemoval a"
  shows "byOrder moderation \<and> byRemoval moderation"
  by (rule ambroses_attribution_of_beauty_to_temperance_fits_the_prior_account_of_proportion_and_the_removal_of_disorder[where proportionate=proportionate and averts=averts and byOrder=byOrder and byRemoval=byRemoval and moderation=moderation, OF assms])

lemma a_discipline_of_outward_action_can_prepare_the_contemplative_even_while_such_action_is_at_rest:
  fixes disposes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and external :: "'a \<Rightarrow> bool"
    and discipline attention :: "'a"
  assumes "disposes discipline attention"
    "external discipline"
    "\<not> external attention"
  shows "disposes discipline attention \<and> discipline \<noteq> attention"
  using assms by blast

lemma richards_distinction_between_thought_and_meditation_admits_one_truth_as_the_end_of_both:
  fixes prepares :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and collection deduction :: "'a"
    and truth :: "'t"
  assumes "prepares collection truth"
    "prepares deduction truth"
    "collection \<noteq> deduction"
  shows "\<exists> t. \<exists> a b. a \<noteq> b \<and> prepares a t \<and> prepares b t"
  by (rule several_acts_of_inquiry_can_terminate_in_one_consideration_of_truth[where prepares=prepares and reception=collection and reasoning=deduction and truth=truth, OF assms])

lemma two_human_preparations_for_one_truth_do_not_multiply_the_final_object:
  fixes prepares :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and collection deduction :: "'a"
    and truth :: "'t"
  assumes "prepares collection truth"
    "prepares deduction truth"
    "collection \<noteq> deduction"
  shows "\<exists> t. \<exists> a b. a \<noteq> b \<and> prepares a t \<and> prepares b t"
  by (rule richards_distinction_between_thought_and_meditation_admits_one_truth_as_the_end_of_both[where prepares=prepares and collection=collection and deduction=deduction and truth=truth, OF assms])

lemma pauls_mirror_distinguishes_knowing_through_a_reflected_effect_from_direct_sight_of_its_source:
  fixes seesLikeness knowsThroughEffect seesSource :: "'p \<Rightarrow> bool"
    and reader :: "'p"
  assumes "seesLikeness reader"
    "\<forall> p. seesLikeness p \<longrightarrow> knowsThroughEffect p"
    "\<not> seesSource reader"
  shows "\<exists> p. knowsThroughEffect p \<and> \<not> seesSource p"
  by (rule a_representation_of_divine_knowledge_is_distinct_from_vision_of_the_divine_essence[where receivesLikeness=seesLikeness and knowsThroughImage=knowsThroughEffect and seesEssence=seesSource and prophet=reader, OF assms])

lemma reading_from_a_mirror_is_a_mediated_operation_ordered_to_knowledge_of_the_cause:
  fixes seesLikeness knowsThroughEffect seesSource :: "'p \<Rightarrow> bool"
    and reader :: "'p"
  assumes "seesLikeness reader"
    "\<forall> p. seesLikeness p \<longrightarrow> knowsThroughEffect p"
    "\<not> seesSource reader"
  shows "\<exists> p. knowsThroughEffect p \<and> \<not> seesSource p"
  by (rule pauls_mirror_distinguishes_knowing_through_a_reflected_effect_from_direct_sight_of_its_source[where seesLikeness=seesLikeness and knowsThroughEffect=knowsThroughEffect and seesSource=seesSource and reader=reader, OF assms])

lemma wonder_can_follow_the_apprehension_of_a_truth_whose_full_measurable_scope_exceeds_the_knower:
  fixes grasps exceeds wonders :: "'e \<Rightarrow> bool"
    and majesty :: "'e"
  assumes "grasps majesty \<and> exceeds majesty"
    "\<forall> e. grasps e \<longrightarrow> exceeds e \<longrightarrow> wonders e"
  shows "\<exists> e. grasps e \<and> exceeds e \<and> wonders e"
  using assms by blast

lemma admiration_is_an_affective_response_to_what_the_knower_has_apprehended:
  fixes grasps exceeds wonders :: "'e \<Rightarrow> bool"
    and majesty :: "'e"
  assumes "grasps majesty \<and> exceeds majesty"
    "\<forall> e. grasps e \<longrightarrow> exceeds e \<longrightarrow> wonders e"
  shows "\<exists> e. grasps e \<and> exceeds e \<and> wonders e"
  by (rule wonder_can_follow_the_apprehension_of_a_truth_whose_full_measurable_scope_exceeds_the_knower[where grasps=grasps and exceeds=exceeds and wonders=wonders and majesty=majesty, OF assms])

lemma marys_hearing_and_a_readers_study_can_receive_an_instruction_through_different_means:
  fixes prepares :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and hearing reading :: "'a"
    and lesson :: "'t"
  assumes "prepares hearing lesson"
    "prepares reading lesson"
    "hearing \<noteq> reading"
  shows "\<exists> t. \<exists> a b. a \<noteq> b \<and> prepares a t \<and> prepares b t"
  by (rule several_acts_of_inquiry_can_terminate_in_one_consideration_of_truth[where prepares=prepares and reception=hearing and reasoning=reading and truth=lesson, OF assms])

lemma the_same_teaching_can_be_received_by_voice_or_in_writing_before_the_learners_own_meditation:
  fixes prepares :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and hearing reading :: "'a"
    and lesson :: "'t"
  assumes "prepares hearing lesson"
    "prepares reading lesson"
    "hearing \<noteq> reading"
  shows "\<exists> t. \<exists> a b. a \<noteq> b \<and> prepares a t \<and> prepares b t"
  by (rule marys_hearing_and_a_readers_study_can_receive_an_instruction_through_different_means[where prepares=prepares and hearing=hearing and reading=reading and lesson=lesson, OF assms])

lemma the_many_steps_of_one_inquiry_need_not_supply_many_principal_ends:
  fixes endOf :: "'a \<Rightarrow> 'e"
    and stages :: "'a \<Rightarrow> bool"
    and reading reasoning :: "'a"
    and truth :: "'e"
  assumes "stages reading"
    "stages reasoning"
    "\<forall> a. stages a \<longrightarrow> endOf a = truth"
  shows "endOf reading = endOf reasoning"
  using assms by metis

end
