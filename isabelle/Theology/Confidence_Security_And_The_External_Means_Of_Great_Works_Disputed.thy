theory Confidence_Security_And_The_External_Means_Of_Great_Works_Disputed
  imports The_Mean_In_Great_Things_And_The_Connection_Of_Virtuous_Habits_Disputed
begin

lemma the_identification_of_magnanimity_with_fortitude_would_exclude_only_a_proper_part_relation:
  fixes properPart :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and magnanimity fortitude :: "'v"
  assumes "magnanimity = fortitude"
    "\<forall> v. \<not> properPart v v"
  shows "\<not> properPart magnanimity fortitude"
  using assms by metis

lemma the_objection_from_dislike_of_danger_requires_fortitude_to_be_an_indiscriminate_desire_for_it:
  fixes indiscriminatelyLovesDanger akinToFortitude :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> indiscriminatelyLovesDanger person"
    "\<forall> p. akinToFortitude p \<longrightarrow> indiscriminatelyLovesDanger p"
  shows "\<not> akinToFortitude person"
  using assms by blast

lemma the_priority_of_good_over_evil_determines_the_rank_of_the_virtues_only_if_rank_follows_their_immediate_objects:
  fixes immediateObject :: "'v \<Rightarrow> 'g"
    and higherObject :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and higherVirtue :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and magnanimity fortitude :: "'v"
  assumes "higherObject (immediateObject magnanimity) (immediateObject fortitude)"
    "\<forall> v w. higherObject (immediateObject v) (immediateObject w) \<longrightarrow> higherVirtue v w"
  shows "higherVirtue magnanimity fortitude"
  using assms by blast

lemma the_classification_in_macrobius_and_andronicus_uses_the_shared_firmness_of_habits_with_different_matters:
  fixes steadyAboutArduous treatsMortalDanger alliedToFortitude :: "'v \<Rightarrow> bool"
    and magnanimity :: "'v"
  assumes "steadyAboutArduous magnanimity"
    "\<not> treatsMortalDanger magnanimity"
    "\<forall> v. steadyAboutArduous v \<longrightarrow> (\<not> treatsMortalDanger v) \<longrightarrow> alliedToFortitude v"
  shows "alliedToFortitude magnanimity"
  by (rule firmness_in_a_lesser_difficulty_explains_the_alliance_with_fortitude[where steadyAboutArduous=steadyAboutArduous and treatsMortalDanger=treatsMortalDanger and magnanimity=magnanimity and alliedToFortitude=alliedToFortitude]) (use assms in auto)+

lemma the_good_of_remaining_unconquered_and_the_good_of_attaining_a_great_object_can_be_named_together_under_different_descriptions:
  fixes firm :: "'v \<Rightarrow> bool"
    and kindOfDifficulty :: "'v \<Rightarrow> 'g"
    and courage magnanimity :: "'v"
  assumes "firm courage"
    "firm magnanimity"
    "kindOfDifficulty courage \<noteq> kindOfDifficulty magnanimity"
  shows "firm courage \<and> firm magnanimity \<and> courage \<noteq> magnanimity"
  by (rule special_matter_distinguishes_cardinal_habits[where matter=kindOfDifficulty]) (use assms in auto)+

lemma readiness_for_a_great_good_does_not_entail_equal_readiness_for_every_trifling_object:
  fixes readyFor :: "'g \<Rightarrow> bool"
    and worthy trifling :: "'g"
  assumes "readyFor worthy"
    "\<not> readyFor trifling"
  shows "readyFor worthy \<and> \<not> (\<forall> g. readyFor g)"
  using assms by blast

lemma the_priority_of_good_among_objects_and_the_difficulty_of_firmness_in_the_face_of_evil_are_different_comparisons:
  fixes higherAsEnd harderToWithstand :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and good evil :: "'g"
  assumes "higherAsEnd good evil"
    "harderToWithstand evil good"
    "\<forall> a b. harderToWithstand a b \<longrightarrow> \<not> harderToWithstand b a"
  shows "higherAsEnd good evil \<and> \<not> harderToWithstand good evil"
  using assms by blast

lemma pauls_confidence_through_christ_challenges_a_definition_of_magnanimity_by_complete_self_sufficiency:
  fixes trustsAnother magnanimous :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "trustsAnother person"
    "\<forall> p. magnanimous p \<longrightarrow> \<not> trustsAnother p"
  shows "\<not> magnanimous person"
  using assms by blast

lemma the_opposition_to_fear_in_isaiah_determines_an_exclusive_affiliation_only_under_a_further_rule:
  fixes displacesFear belongsOnlyToFortitude :: "'a \<Rightarrow> bool"
    and confidence :: "'a"
  assumes "displacesFear confidence"
    "\<forall> a. displacesFear a \<longrightarrow> belongsOnlyToFortitude a"
  shows "belongsOnlyToFortitude confidence"
  using assms by blast

lemma the_promised_reward_for_confidence_in_hebrews_does_not_by_itself_identify_a_distinct_habit:
  fixes promisedReward distinctVirtue :: "'a \<Rightarrow> bool"
    and confidence :: "'a"
  assumes "promisedReward confidence"
    "\<forall> a. promisedReward a \<longrightarrow> distinctVirtue a"
  shows "distinctVirtue confidence"
  using assms by blast

lemma the_integral_work_called_confidence_has_a_place_in_ciceros_division_of_fortitude:
  "\<exists>m s. courage_component m s = Confidence_In_Undertaking"
proof -
  from each_of_ciceros_four_parts_answers_a_distinct_work_of_fortitude
  have all_parts: "\<forall>p :: courageous_component. \<exists>m s. courage_component m s = p" by (rule conjunct1)
  from all_parts[THEN spec, of Confidence_In_Undertaking] show ?thesis .
qed

lemma the_help_of_a_friend_can_ground_confidence_without_claiming_that_a_human_person_needs_no_assistance:
  fixes trustsPromisedHelp firmlyHopes confident :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "trustsPromisedHelp person"
    "\<forall> p. trustsPromisedHelp p \<longrightarrow> firmlyHopes p"
    "\<forall> p. firmlyHopes p \<longrightarrow> confident p"
  shows "confident person"
  by (rule credible_promised_assistance_can_strengthen_hope[where trustsPromisedHelp=trustsPromisedHelp and firmlyHopes=firmlyHopes]) (use assms in auto)+

lemma the_relation_of_strengthened_hope_to_fear_differs_from_its_relation_to_despair_about_the_same_good:
  fixes object :: "'a \<Rightarrow> 'g"
    and apprehendedGood apprehendedEvil :: "'g \<Rightarrow> bool"
    and fear hope :: "'a"
  assumes "apprehendedEvil (object fear)"
    "apprehendedGood (object hope)"
    "\<forall> g. apprehendedGood g \<longrightarrow> \<not> apprehendedEvil g"
  shows "object fear \<noteq> object hope"
  by (rule fear_and_hope_distinguished_by_object[where apprehendedGood=apprehendedGood and apprehendedEvil=apprehendedEvil]) (use assms in auto)+

lemma a_variation_in_the_firmness_of_hope_need_not_introduce_a_new_species_of_virtue:
  fixes matter :: "'a \<Rightarrow> 'm"
    and kind :: "'a \<Rightarrow> 's"
    and confident ordinary :: "'a"
  assumes "matter confident = matter ordinary"
    "\<forall> a b. matter a = matter b \<longrightarrow> kind a = kind b"
  shows "kind confident = kind ordinary"
  using assms by blast

lemma equating_security_with_fortitude_requires_every_quiet_condition_to_constitute_the_whole_virtue:
  fixes quietInFear hasFortitude :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "quietInFear person"
    "\<forall> p. quietInFear p \<longrightarrow> hasFortitude p"
  shows "hasFortitude person"
  using assms by blast

lemma deriving_security_from_absence_of_care_conflicts_with_second_timothy_only_under_an_unrestricted_reading:
  fixes secure caresForWorthyWork :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "caresForWorthyWork person"
    "\<forall> p. secure p \<longrightarrow> \<not> caresForWorthyWork p"
  shows "\<not> secure person"
  using assms by blast

lemma jobs_description_of_security_as_reward_excludes_its_present_role_only_if_reward_has_no_earlier_participation:
  fixes promisedReward presentCondition :: "'g \<Rightarrow> bool"
    and security :: "'g"
  assumes "promisedReward security"
    "\<forall> g. promisedReward g \<longrightarrow> \<not> presentCondition g"
  shows "\<not> presentCondition security"
  using assms by blast

lemma the_quiet_cicero_attributes_to_the_great_souled_person_can_remove_an_obstacle_to_hope:
  fixes secure freeOfParalyzingFear facesHopeObstacle :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "secure person"
    "\<forall> p. secure p \<longrightarrow> freeOfParalyzingFear p"
    "\<forall> p. facesHopeObstacle p \<longrightarrow> \<not> freeOfParalyzingFear p"
  shows "\<not> facesHopeObstacle person"
  by (rule removing_fear_can_assist_magnanimity_by_removing_an_impediment_to_hope[where secure=secure and freeOfParalyzingFear=freeOfParalyzingFear]) (use assms in auto)+

lemma mere_quiet_cannot_supply_firmness_of_character_when_a_person_has_failed_to_appreciate_a_good:
  fixes disregardsGood lacksDueFear virtuousFearlessness :: "'a \<Rightarrow> bool"
    and attitude :: "'a"
  assumes "disregardsGood attitude"
    "\<forall> a. disregardsGood a \<longrightarrow> lacksDueFear a"
    "\<forall> a. virtuousFearlessness a \<longrightarrow> \<not> lacksDueFear a"
  shows "\<not> virtuousFearlessness attitude"
  by (rule absence_of_fear_can_reflect_a_defective_appreciation_of_a_good[where disregardsProperGood=disregardsGood and lacksDueFear=lacksDueFear]) (use assms in auto)+

lemma an_appropriate_cessation_of_worry_can_coexist_with_attention_to_the_good_one_ought_to_do:
  fixes freeOfUndueWorry caresForWorthyWork :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "freeOfUndueWorry person"
    "caresForWorthyWork person"
  shows "\<not> (\<forall> p. freeOfUndueWorry p \<longrightarrow> \<not> caresForWorthyWork p)"
  using assms by blast

lemma incipient_security_as_a_condition_of_virtue_is_compatible_with_perfect_security_as_reward:
  fixes begins complete :: "'r \<Rightarrow> 's \<Rightarrow> bool"
    and present future :: "'s"
    and security :: "'r"
  assumes "begins security present \<and> \<not> complete security present"
    "complete security future"
  shows "begins security present \<and> complete security future \<and> present \<noteq> future"
  by (rule a_reward_can_begin_before_its_completion[where begins=begins and complete=complete and present=present and future=future and reward=security]) (use assms in auto)+

lemma senecas_sufficiency_claim_excludes_external_help_only_if_sufficiency_to_exist_is_sufficiency_for_every_exercise:
  fixes selfSufficient canUseExternalHelp :: "'v \<Rightarrow> bool"
    and magnanimity :: "'v"
  assumes "selfSufficient magnanimity"
    "\<forall> v. selfSufficient v \<longrightarrow> \<not> canUseExternalHelp v"
  shows "\<not> canUseExternalHelp magnanimity"
  using assms by blast

lemma ciceros_contempt_for_fortune_excludes_usefulness_only_if_the_evaluations_are_incompatible:
  fixes heldLightly usefulForAction :: "'g \<Rightarrow> bool"
    and wealth :: "'g"
  assumes "heldLightly wealth"
    "\<forall> g. heldLightly g \<longrightarrow> \<not> usefulForAction g"
  shows "\<not> usefulForAction wealth"
  using assms by blast

lemma absence_of_great_sorrow_at_a_loss_implies_no_usefulness_only_given_a_rule_about_emotional_response:
  fixes helpful deeplyGrievedIfLost :: "'g \<Rightarrow> bool"
    and resource :: "'g"
  assumes "\<not> deeplyGrievedIfLost resource"
    "\<forall> g. helpful g \<longrightarrow> deeplyGrievedIfLost g"
  shows "\<not> helpful resource"
  using assms by blast

lemma resources_can_assist_a_great_work_by_enabling_its_execution:
  fixes hasMeans canExecute :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and goodWork :: "'a \<Rightarrow> bool"
    and person :: "'p"
    and work :: "'a"
  assumes "hasMeans person work"
    "goodWork work"
    "\<forall> p a. hasMeans p a \<longrightarrow> goodWork a \<longrightarrow> canExecute p a"
  shows "canExecute person work"
  by (rule external_goods_can_aid_execution_without_constituting_the_virtue[where hasMeans=hasMeans and goodWork=goodWork]) (use assms in auto)+

lemma a_person_can_have_the_habit_without_the_external_means_for_a_particular_large_work:
  fixes hasHabit hasMeans canDoThisWork :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "hasHabit person"
    "\<not> hasMeans person"
    "\<forall> p. canDoThisWork p \<longrightarrow> hasMeans p"
  shows "hasHabit person \<and> \<not> canDoThisWork person"
  using assms by blast

lemma treating_wealth_as_an_instrument_need_not_commit_an_agent_to_doing_wrong_for_it:
  fixes useful justifiesWrong :: "'g \<Rightarrow> bool"
    and means :: "'g"
  assumes "useful means"
    "\<not> justifiesWrong means"
  shows "\<not> (\<forall> g. useful g \<longrightarrow> justifiesWrong g)"
  using assms by blast

lemma valuing_an_external_good_as_useful_does_not_entail_distress_proportionate_to_the_loss_of_a_final_good:
  fixes useful rankedGreat deeplyGrievedIfLost :: "'g \<Rightarrow> bool"
    and resource :: "'g"
  assumes "useful resource"
    "\<not> rankedGreat resource"
    "\<forall> g. deeplyGrievedIfLost g \<longrightarrow> rankedGreat g"
  shows "useful resource \<and> \<not> deeplyGrievedIfLost resource"
  using assms by blast

end
