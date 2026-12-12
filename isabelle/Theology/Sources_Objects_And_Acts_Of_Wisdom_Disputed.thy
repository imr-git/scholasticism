theory Sources_Objects_And_Acts_Of_Wisdom_Disputed
  imports The_Mode_And_Order_Of_Neighbor_Love_Disputed Charity_And_Wisdom
begin

lemma the_objection_from_james_requires_every_use_of_the_word_wisdom_to_name_the_same_holy_gift:
  fixes calledWisdom gift usedForEvil :: "'h \<Rightarrow> bool"
    and earthly :: "'h"
  assumes "calledWisdom earthly \<and> usedForEvil earthly"
    "\<forall> h. gift h \<longrightarrow> \<not> usedForEvil h"
  shows "\<not> (\<forall> h. calledWisdom h \<longrightarrow> gift h)"
  using assms by blast

lemma the_objection_from_augustines_knowledge_of_divine_things_requires_an_exhaustive_division_between_acquired_virtue_and_faith:
  fixes divineKnowledge acquired faith virtue :: "'h \<Rightarrow> bool"
    and wisdom :: "'h"
  assumes "divineKnowledge wisdom"
    "\<forall> h. divineKnowledge h \<longrightarrow> acquired h \<or> faith h"
    "\<forall> h. acquired h \<longrightarrow> virtue h"
    "\<forall> h. faith h \<longrightarrow> virtue h"
  shows "virtue wisdom"
  using assms by blast

lemma the_objection_from_the_versions_of_job_reads_piety_or_fear_is_wisdom_as_identity_of_gifts:
  fixes wisdom piety :: "'h"
    and countedSeparately :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes "wisdom = piety"
    "\<forall> x y. countedSeparately x y \<longrightarrow> x \<noteq> y"
  shows "\<not> countedSeparately wisdom piety"
  using assms by blast

lemma isaiah_eleven_supplies_a_scriptural_enumeration_of_wisdom_among_the_gifts_of_the_spirit:
  fixes namedInIsaiah countedAsGift :: "'h \<Rightarrow> bool"
    and wisdom :: "'h"
  assumes "namedInIsaiah wisdom"
    "\<forall> h. namedInIsaiah h \<longrightarrow> countedAsGift h"
  shows "countedAsGift wisdom"
  using assms by blast

lemma skill_in_pursuing_a_misordered_end_is_compatible_with_failure_of_wisdom_about_the_final_good:
  fixes skilledToward :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and dueEnd :: "'e \<Rightarrow> bool"
    and wiseWithoutQualification :: "'p \<Rightarrow> bool"
    and agent :: "'p"
    and ultimateForAgent :: "'e"
  assumes "skilledToward agent ultimateForAgent"
    "\<not> dueEnd ultimateForAgent"
    "\<forall> p. wiseWithoutQualification p \<longrightarrow> skilledToward p ultimateForAgent \<longrightarrow> dueEnd ultimateForAgent"
  shows "skilledToward agent ultimateForAgent \<and> \<not> wiseWithoutQualification agent"
  using assms by blast

lemma the_gift_of_judgment_can_presuppose_assent_without_being_identified_with_the_acquired_study_of_its_subject:
  fixes possessesGift judgesByDivineTruth assentsToTruth :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. possessesGift p \<longrightarrow> judgesByDivineTruth p"
    "\<forall> p. judgesByDivineTruth p \<longrightarrow> assentsToTruth p"
  shows "\<forall> p. possessesGift p \<longrightarrow> assentsToTruth p"
  using assms by blast

lemma piety_and_fear_can_manifest_the_same_judgment_without_becoming_identical_gifts:
  fixes manifests :: "'a \<Rightarrow> 'j \<Rightarrow> bool"
    and piety fear :: "'a"
    and judgedContent :: "'j"
  assumes "manifests piety judgedContent"
    "manifests fear judgedContent"
    "piety \<noteq> fear"
  shows "\<not> (\<forall> x y j. manifests x j \<longrightarrow> manifests y j \<longrightarrow> x = y)"
  using assms by blast

lemma identifying_wisdom_with_charity_would_transfer_charitys_subject_to_wisdom:
  fixes subjectOf :: "'h \<Rightarrow> 'f"
    and wisdom charity :: "'h"
    and will intellect :: "'f"
  assumes "wisdom = charity"
    "subjectOf charity = will"
    "will \<noteq> intellect"
  shows "subjectOf wisdom \<noteq> intellect"
  using assms by metis

lemma the_objection_from_taste_transfers_a_latin_derivation_to_the_psychological_subject_of_wisdom:
  fixes namedForTaste affectiveSeat :: "'h \<Rightarrow> bool"
    and wisdom :: "'h"
  assumes "namedForTaste wisdom"
    "\<forall> h. namedForTaste h \<longrightarrow> affectiveSeat h"
  shows "affectiveSeat wisdom"
  using assms by blast

lemma the_objection_from_understanding_requires_one_gift_to_exhaust_all_operations_of_intellect:
  fixes intellectuallyReceived neededAlongsideUnderstanding :: "'h \<Rightarrow> bool"
    and wisdom :: "'h"
  assumes "\<forall> h. intellectuallyReceived h \<longrightarrow> \<not> neededAlongsideUnderstanding h"
    "neededAlongsideUnderstanding wisdom"
  shows "\<not> intellectuallyReceived wisdom"
  using assms by blast

lemma gregorys_contrast_with_folly_assigns_wisdom_to_intellect_when_contraries_share_a_subject:
  fixes seat :: "'h \<Rightarrow> 'f"
    and opposed :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and wisdom folly :: "'h"
    and intellect :: "'f"
  assumes "opposed wisdom folly"
    "seat folly = intellect"
    "\<forall> x y. opposed x y \<longrightarrow> seat x = seat y"
  shows "seat wisdom = intellect"
  using assms by metis

lemma the_role_of_charity_as_cause_of_connatural_judgment_explains_the_affective_language_ascribed_to_augustine:
  fixes lovesGod hasAffinity judgesThroughAffinity :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "lovesGod person"
    "\<forall> p. lovesGod p \<longrightarrow> hasAffinity p"
    "\<forall> p. hasAffinity p \<longrightarrow> judgesThroughAffinity p"
  shows "hasAffinity person \<and> judgesThroughAffinity person"
  using assms by (rule love_can_cause_a_connatural_judgment_whose_act_is_intellectual)

lemma a_latin_wordplay_absent_in_greek_cannot_by_itself_establish_a_reading_independent_of_the_language:
  fixes supportsWordplay :: "'l \<Rightarrow> bool"
    and latin greek :: "'l"
  assumes "supportsWordplay latin"
    "\<not> supportsWordplay greek"
  shows "supportsWordplay latin \<and> \<not> (\<forall> language. supportsWordplay language)"
  using assms by blast

lemma one_intellect_can_house_distinct_gifts_if_apprehension_and_judgment_are_distinct_acts:
  fixes perfects :: "'h \<Rightarrow> 'a"
    and understanding wisdom :: "'h"
    and apprehension judgedContent :: "'a"
  assumes "perfects understanding = apprehension"
    "perfects wisdom = judgedContent"
    "apprehension \<noteq> judgedContent"
  shows "understanding \<noteq> wisdom"
  using assms by metis

lemma the_objection_from_the_excellence_of_gift_wisdom_assumes_that_a_higher_wisdom_retains_the_restriction_to_speculation:
  fixes higher :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and speculativeOnly :: "'h \<Rightarrow> bool"
    and gift acquired :: "'h"
  assumes "higher gift acquired"
    "speculativeOnly acquired"
    "\<forall> x y. higher x y \<longrightarrow> speculativeOnly y \<longrightarrow> speculativeOnly x"
  shows "speculativeOnly gift"
  using assms by blast

lemma the_objection_from_contingency_requires_the_object_contemplated_and_the_deed_directed_to_share_the_same_modality:
  fixes eternal contingent directsAction :: "'r \<Rightarrow> bool"
    and divineRule :: "'r"
  assumes "eternal divineRule"
    "\<forall> r. eternal r \<longrightarrow> \<not> contingent r"
    "\<forall> r. directsAction r \<longrightarrow> contingent r"
  shows "\<not> directsAction divineRule"
  using assms by blast

lemma the_objection_from_wisdoms_sweetness_treats_the_burden_of_action_as_belonging_to_its_directing_rule:
  fixes freeOfBitterness burdensome practical :: "'h \<Rightarrow> bool"
    and wisdom :: "'h"
  assumes "freeOfBitterness wisdom"
    "\<forall> h. practical h \<longrightarrow> burdensome h"
    "\<forall> h. freeOfBitterness h \<longrightarrow> \<not> burdensome h"
  shows "\<not> practical wisdom"
  using assms by blast

lemma pauls_instruction_to_walk_in_wisdom_supplies_an_instance_of_wisdom_in_conduct:
  fixes conductTowardOthers directedByWisdom :: "'a \<Rightarrow> bool"
    and walk :: "'a"
  assumes "conductTowardOthers walk"
    "directedByWisdom walk"
  shows "\<exists> a. conductTowardOthers a \<and> directedByWisdom a"
  using assms by blast

lemma a_more_extensive_capacity_can_include_direction_of_action_in_addition_to_contemplation:
  fixes inAcquiredScope inGiftScope practical :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "\<forall> a. inAcquiredScope a \<longrightarrow> inGiftScope a"
    "inGiftScope deed \<and> practical deed"
    "\<forall> a. inAcquiredScope a \<longrightarrow> \<not> practical a"
  shows "(\<forall> a. inAcquiredScope a \<longrightarrow> inGiftScope a) \<and> (\<exists> a. inGiftScope a \<and> \<not> inAcquiredScope a)"
  using assms by blast

lemma a_necessary_divine_rule_can_supply_a_judgment_about_a_contingent_deed_without_transferring_its_modality:
  fixes necessaryRule :: "'r \<Rightarrow> bool"
    and appliesTo directs :: "'r \<Rightarrow> 'a \<Rightarrow> bool"
    and contingent :: "'a \<Rightarrow> bool"
    and divineRule :: "'r"
    and deed :: "'a"
  assumes "necessaryRule divineRule"
    "appliesTo divineRule deed"
    "\<forall> r a. necessaryRule r \<longrightarrow> appliesTo r a \<longrightarrow> directs r a"
    "contingent deed"
  shows "contingent deed \<and> (\<exists> r. necessaryRule r \<and> directs r deed)"
proof (rule conjI)
  show "contingent deed" using assms(4) .
  from assms(1-3) show "\<exists>r. necessaryRule r \<and> directs r deed" by (rule wisdom_can_direct_a_human_act_by_a_divine_rule)
qed

lemma contemplation_can_precede_the_application_of_the_same_principle_to_an_act:
  fixes priorTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and belongsToWisdom :: "'a \<Rightarrow> bool"
    and contemplation direction :: "'a"
  assumes "priorTo contemplation direction"
    "belongsToWisdom contemplation \<and> belongsToWisdom direction"
    "\<forall> a. \<not> priorTo a a"
  shows "belongsToWisdom direction \<and> contemplation \<noteq> direction"
  using assms by metis

end
