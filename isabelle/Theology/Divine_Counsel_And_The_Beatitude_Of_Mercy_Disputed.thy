theory Divine_Counsel_And_The_Beatitude_Of_Mercy_Disputed
  imports Good_Counsel_Ordinary_And_Exceptional_Judgment_Disputed Prudence_Gift_Of_Counsel
begin

lemma the_objection_from_eubulias_sufficiency_excludes_further_aid_only_under_an_unrestricted_claim_of_sufficiency:
  fixes whollyProvided needsGift :: "'a \<Rightarrow> bool"
    and deliberation :: "'a"
  assumes "whollyProvided deliberation"
    "\<forall> a. whollyProvided a \<longrightarrow> \<not> needsGift a"
  shows "\<not> needsGift deliberation"
  using assms by blast

lemma simons_special_ability_to_give_counsel_would_exclude_a_common_gift_only_if_the_two_abilities_were_identical:
  fixes hasSpirit givesCounsel :: "'p \<Rightarrow> bool"
    and otherRecipient :: "'p"
  assumes "hasSpirit otherRecipient \<and> \<not> givesCounsel otherRecipient"
  shows "\<not> (\<forall> p. hasSpirit p \<longrightarrow> givesCounsel p)"
  using assms by blast

lemma the_objection_from_romans_assumes_being_led_excludes_all_deliberation_in_the_person_led:
  fixes adopted ledBySpirit deliberates :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. adopted p \<longrightarrow> ledBySpirit p"
    "\<forall> p. ledBySpirit p \<longrightarrow> \<not> deliberates p"
  shows "\<forall> p. adopted p \<longrightarrow> \<not> deliberates p"
  using assms by blast

lemma isaiahs_naming_of_the_spirit_of_counsel_and_fortitude_supplies_two_members_of_the_gift_list:
  fixes namedByIsaiah gift :: "'h \<Rightarrow> bool"
    and counsel fortitude :: "'h"
  assumes "namedByIsaiah counsel \<and> namedByIsaiah fortitude"
    "counsel \<noteq> fortitude"
    "\<forall> h. namedByIsaiah h \<longrightarrow> gift h"
  shows "\<exists> x y. x \<noteq> y \<and> gift x \<and> gift y"
  using assms by blast

lemma human_practical_knowledge_can_have_a_limit_where_a_more_comprehensive_counsel_can_provide_direction:
  fixes humanKnows divineKnows practical :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "practical caseInPoint \<and> \<not> humanKnows caseInPoint"
    "\<forall> c. practical c \<longrightarrow> divineKnows c"
  shows "\<exists> c. divineKnows c \<and> \<not> humanKnows c"
  using assms by blast

lemma common_reception_of_needed_counsel_does_not_entail_a_universal_call_to_advise_others:
  fixes holy receivesNeededCounsel advisesOthers :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "\<forall> p. holy p \<longrightarrow> receivesNeededCounsel p"
    "holy recipient"
    "\<not> advisesOthers recipient"
  shows "receivesNeededCounsel recipient \<and> \<not> (\<forall> p. holy p \<longrightarrow> advisesOthers p)"
  using assms by blast

lemma the_spirits_guidance_can_take_effect_through_the_rational_agents_own_deliberation:
  fixes rational movedBySpirit counselsUnderGuidance :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "rational person"
    "movedBySpirit person"
    "\<forall> p. rational p \<longrightarrow> movedBySpirit p \<longrightarrow> counselsUnderGuidance p"
  shows "counselsUnderGuidance person"
  using assms by (rule divine_guidance_can_move_a_rational_agent_through_its_own_inquiry)

lemma the_objection_from_the_order_of_acts_assumes_the_name_of_a_higher_gift_must_be_the_name_of_the_highest_human_act:
  fixes nameOfGift :: "'a"
    and counsel command :: "'a"
  assumes "nameOfGift = command"
    "counsel \<noteq> command"
  shows "nameOfGift \<noteq> counsel"
  using assms by metis

lemma the_assistance_of_knowledge_excludes_counsel_only_if_a_virtue_can_receive_assistance_from_only_one_gift:
  fixes helpsPrudence :: "'h \<Rightarrow> bool"
    and knowledge counsel :: "'h"
  assumes "helpsPrudence knowledge"
    "\<forall> x y. helpsPrudence x \<longrightarrow> helpsPrudence y \<longrightarrow> x = y"
    "knowledge \<noteq> counsel"
  shows "\<not> helpsPrudence counsel"
  using assms by blast

lemma the_objection_from_active_direction_treats_receiving_direction_as_incompatible_with_its_exercise:
  fixes receivesDirection directs :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "receivesDirection person"
    "\<forall> p. receivesDirection p \<longrightarrow> \<not> directs p"
  shows "\<not> directs person"
  using assms by blast

lemma the_gift_of_counsel_and_prudence_share_a_field_in_actions_ordered_to_an_end:
  fixes serves :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and consideredByGift consideredByPrudence :: "'a \<Rightarrow> bool"
    and action :: "'a"
    and endGood :: "'e"
  assumes "serves action endGood"
    "\<forall> a e. serves a e \<longrightarrow> consideredByGift a"
    "\<forall> a e. serves a e \<longrightarrow> consideredByPrudence a"
  shows "\<exists> a. consideredByGift a \<and> consideredByPrudence a"
  using assms by blast

lemma naming_the_gift_by_received_counsel_can_reflect_the_point_of_view_of_the_person_being_moved:
  fixes counsels :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and giver receiver :: "'p"
  assumes "counsels giver receiver"
    "\<not> counsels receiver giver"
  shows "counsels giver receiver \<and> giver \<noteq> receiver"
  using assms by metis

lemma indirect_assistance_from_knowledge_can_coexist_with_the_direct_correspondence_of_counsel:
  fixes assists directlyCorresponds :: "'h \<Rightarrow> bool"
    and knowledge counsel :: "'h"
  assumes "assists knowledge \<and> \<not> directlyCorresponds knowledge"
    "directlyCorresponds counsel"
    "\<forall> h. directlyCorresponds h \<longrightarrow> assists h"
  shows "assists knowledge \<and> assists counsel \<and> knowledge \<noteq> counsel"
  using assms by metis

lemma a_recipient_of_divine_direction_can_in_turn_direct_another_person:
  fixes directs :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and divineSource person neighbor :: "'p"
  assumes "directs divineSource person"
    "\<forall> p. directs divineSource p \<longrightarrow> directs p neighbor"
  shows "\<exists> p. directs divineSource p \<and> directs p neighbor"
  using assms by blast

lemma the_objection_from_possessing_the_end_assumes_there_is_no_further_act_ordered_to_any_end:
  fixes blessed hasActForEnd receivesCounsel :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "blessed person"
    "\<forall> p. blessed p \<longrightarrow> \<not> hasActForEnd p"
    "\<forall> p. receivesCounsel p \<longrightarrow> hasActForEnd p"
  shows "\<not> receivesCounsel person"
  using assms by blast

lemma removal_of_anxious_doubt_would_exclude_counsel_only_if_every_exercise_of_the_gift_required_it:
  fixes anxiousDoubt receivesCounsel :: "'p \<Rightarrow> bool"
    and blessed :: "'p"
  assumes "\<not> anxiousDoubt blessed"
    "\<forall> p. receivesCounsel p \<longrightarrow> anxiousDoubt p"
  shows "\<not> receivesCounsel blessed"
  using assms by blast

lemma the_objection_from_divine_likeness_requires_transferring_the_absence_of_any_counselor_to_the_blessed:
  fixes like :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and receivesCounsel :: "'p \<Rightarrow> bool"
    and god blessed :: "'p"
  assumes "like blessed god"
    "\<not> receivesCounsel god"
    "\<forall> x y. like x y \<longrightarrow> \<not> receivesCounsel y \<longrightarrow> \<not> receivesCounsel x"
  shows "\<not> receivesCounsel blessed"
  using assms by blast

lemma gregory_describes_a_case_of_counsel_in_the_heavenly_court:
  fixes heavenly counsel :: "'a \<Rightarrow> bool"
    and deliberation :: "'a"
  assumes "heavenly deliberation \<and> counsel deliberation"
  shows "\<not> (\<forall> a. heavenly a \<longrightarrow> \<not> counsel a)"
  using assms by blast

lemma attainment_of_the_end_by_one_person_leaves_room_for_ministry_concerning_another_persons_attainment:
  fixes possessesEnd :: "'p \<Rightarrow> bool"
    and helpsTowardEnd :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and saint wayfarer :: "'p"
  assumes "possessesEnd saint"
    "helpsTowardEnd saint wayfarer"
    "\<not> possessesEnd wayfarer"
  shows "\<exists> p q. p \<noteq> q \<and> possessesEnd p \<and> helpsTowardEnd p q"
  using assms by metis

lemma continuing_receptivity_in_glory_can_outlast_the_earthly_doubt_preceding_the_wayfarers_inquiry:
  fixes subjectToGod followsSpirit anxiousDoubt :: "'p \<Rightarrow> bool"
    and blessed :: "'p"
  assumes "subjectToGod blessed"
    "\<forall> x. subjectToGod x \<longrightarrow> followsSpirit x"
    "\<not> anxiousDoubt blessed"
  shows "followsSpirit blessed \<and> \<not> anxiousDoubt blessed"
  using assms by (rule the_essence_of_a_gift_remains_in_glory)

lemma god_as_giver_and_the_blessed_as_recipients_can_stand_in_one_relation_without_exchanging_its_direction:
  fixes givesCounsel :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and god saint :: "'p"
  assumes "givesCounsel god saint"
    "\<forall> x. \<not> givesCounsel x god"
  shows "givesCounsel god saint \<and> \<not> givesCounsel saint god \<and> god \<noteq> saint"
  using assms by metis

lemma the_universal_reach_of_counsel_leaves_open_a_difference_in_practical_priority:
  fixes virtuous guided especiallyUseful :: "'a \<Rightarrow> bool"
    and mercy otherAct :: "'a"
  assumes "\<forall> a. virtuous a \<longrightarrow> guided a"
    "virtuous mercy \<and> virtuous otherAct"
    "especiallyUseful mercy \<and> \<not> especiallyUseful otherAct"
  shows "\<not> (\<forall> a b. guided a \<longrightarrow> guided b \<longrightarrow> (especiallyUseful a \<longleftrightarrow> especiallyUseful b))"
  using assms by blast

lemma restricting_counsel_to_optional_perfection_would_exclude_any_necessary_work_of_mercy:
  fixes necessary underCounsel :: "'a \<Rightarrow> bool"
    and mercy :: "'a"
  assumes "necessary mercy"
    "\<forall> a. underCounsel a \<longrightarrow> \<not> necessary a"
  shows "\<not> underCounsel mercy"
  using assms by blast

lemma the_argument_from_the_list_of_fruits_requires_an_explicit_separate_name_for_every_corresponding_gift:
  fixes explicitlyNamedFruit correspondsToBeatitude :: "'h \<Rightarrow> bool"
    and counsel :: "'h"
  assumes "\<not> explicitlyNamedFruit counsel"
    "\<forall> h. correspondsToBeatitude h \<longrightarrow> explicitlyNamedFruit h"
  shows "\<not> correspondsToBeatitude counsel"
  using assms by blast

lemma augustines_reading_of_the_merciful_points_to_two_operations_forgiving_and_giving:
  fixes remedy counselDirects :: "'a \<Rightarrow> bool"
    and forgiving giving :: "'a"
  assumes "remedy forgiving \<and> remedy giving"
    "\<forall> a. remedy a \<longrightarrow> counselDirects a"
  shows "counselDirects forgiving \<and> counselDirects giving"
  using assms by blast

lemma directing_all_virtuous_acts_does_not_by_itself_rule_out_a_distinctive_correspondence_with_mercy:
  fixes virtuous guided especiallyUseful :: "'a \<Rightarrow> bool"
    and mercy otherAct :: "'a"
  assumes "\<forall> a. virtuous a \<longrightarrow> guided a"
    "virtuous mercy \<and> virtuous otherAct"
    "especiallyUseful mercy \<and> \<not> especiallyUseful otherAct"
  shows "guided mercy \<and> guided otherAct \<and> mercy \<noteq> otherAct"
  using assms by metis

lemma the_gift_of_counsel_can_direct_both_required_and_optional_works_serving_the_end:
  fixes servesEnd necessary directed :: "'a \<Rightarrow> bool"
    and requiredAid additionalAid :: "'a"
  assumes "servesEnd requiredAid \<and> servesEnd additionalAid"
    "necessary requiredAid \<and> \<not> necessary additionalAid"
    "\<forall> a. servesEnd a \<longrightarrow> directed a"
  shows "(\<exists> a. directed a \<and> necessary a) \<and> (\<exists> a. directed a \<and> \<not> necessary a)"
  using assms by blast

lemma a_fruit_can_belong_to_the_merciful_operation_directed_by_counsel_without_naming_the_cognitive_act:
  fixes directs :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and fruitOf :: "'f \<Rightarrow> 'a \<Rightarrow> bool"
    and counsel compassionateAct :: "'a"
    and kindness :: "'f"
  assumes "directs counsel compassionateAct"
    "fruitOf kindness compassionateAct"
    "\<not> fruitOf kindness counsel"
  shows "\<exists> a. directs counsel a \<and> fruitOf kindness a \<and> a \<noteq> counsel"
  using assms by metis

end
