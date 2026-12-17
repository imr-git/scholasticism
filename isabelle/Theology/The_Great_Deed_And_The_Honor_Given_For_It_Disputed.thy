theory The_Great_Deed_And_The_Honor_Given_For_It_Disputed
  imports Daring_After_Counsel_And_The_Direct_Opposition_Of_A_Vice_Disputed
begin

lemma the_objection_excludes_honor_only_if_what_is_desirable_cannot_also_be_considered_as_arduous:
  fixes desirable arduous :: "'g \<Rightarrow> bool"
    and honor :: "'g"
  assumes "desirable honor"
    "\<forall> g. desirable g \<longrightarrow> \<not> arduous g"
  shows "\<not> arduous honor"
  using assms by blast

lemma denying_that_honor_is_a_passion_excludes_it_only_if_every_object_related_to_the_virtue_must_itself_be_a_passion:
  fixes passion concernsMagnanimity :: "'g \<Rightarrow> bool"
    and honor :: "'g"
  assumes "\<not> passion honor"
    "\<forall> g. concernsMagnanimity g \<longrightarrow> passion g"
  shows "\<not> concernsMagnanimity honor"
  using assms by blast

lemma the_objection_assumes_that_doing_what_is_worthy_of_honor_requires_desiring_the_external_recognition:
  fixes pursuesGreatActs desiresRecognition :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> desiresRecognition person"
    "\<forall> p. pursuesGreatActs p \<longrightarrow> desiresRecognition p"
  shows "\<not> pursuesGreatActs person"
  using assms by blast

lemma aristotles_assignment_of_honor_as_matter_preserves_the_distinction_between_deserving_and_receiving_it:
  fixes worthyOf receives :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and deed :: "'a"
    and honor :: "'h"
  assumes "worthyOf deed honor"
    "\<not> receives deed honor"
  shows "\<not> (\<forall> a h. worthyOf a h \<longrightarrow> receives a h)"
  by (rule a_great_act_worthy_of_honor_and_honor_itself_play_different_roles[where deed=deed and honor=honor]) (use assms in auto)+

lemma the_arduous_aspect_of_a_desirable_good_distinguishes_the_object_of_hope_from_an_easy_good_simply_desired:
  fixes desired hoped arduous futureGood possible :: "'g \<Rightarrow> bool"
    and easy :: "'g"
  assumes "\<forall> g. hoped g \<longrightarrow> futureGood g \<and> arduous g \<and> possible g"
    "desired easy"
    "\<not> arduous easy"
  shows "desired easy \<and> \<not> hoped easy"
  by (rule hope_is_narrower_than_desire[where arduous=arduous and futureGood=futureGood and possible=possible]) (use assms in auto)+

lemma honor_can_be_the_indirect_matter_of_magnanimity_through_its_being_the_object_of_hope:
  fixes regulates :: "'v \<Rightarrow> 'p \<Rightarrow> bool"
    and hasObject :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and concernsIndirectly :: "'v \<Rightarrow> 'g \<Rightarrow> bool"
    and magnanimity :: "'v"
    and hope :: "'p"
    and honor :: "'g"
  assumes "regulates magnanimity hope"
    "hasObject hope honor"
    "\<forall> v p g. regulates v p \<longrightarrow> hasObject p g \<longrightarrow> concernsIndirectly v g"
  shows "concernsIndirectly magnanimity honor"
  using assms by blast

lemma indifference_to_applause_can_coexist_with_a_commitment_to_an_act_worthy_of_honor:
  fixes worthyOfHonor aimedAtApplause :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "worthyOfHonor deed"
    "\<not> aimedAtApplause deed"
  shows "\<not> (\<forall> a. worthyOfHonor a \<longrightarrow> aimedAtApplause a)"
  using assms by blast

lemma incidental_variation_in_honor_as_such_does_not_settle_the_difficulty_of_its_right_use:
  fixes equallyHonors sameSpecialMatter :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and great small :: "'h"
  assumes "equallyHonors great small"
    "\<forall> a b. equallyHonors a b \<longrightarrow> sameSpecialMatter a b"
  shows "sameSpecialMatter great small"
  using assms by blast

lemma the_parallel_with_meekness_requires_the_same_role_for_magnitude_in_two_different_kinds_of_matter:
  fixes restrictedToGreat :: "'v \<Rightarrow> bool"
    and meekness magnanimity :: "'v"
  assumes "\<not> restrictedToGreat meekness"
    "restrictedToGreat magnanimity \<longrightarrow> restrictedToGreat meekness"
  shows "\<not> restrictedToGreat magnanimity"
  using assms by blast

lemma an_objection_from_relative_nearness_requires_virtues_to_deal_with_every_intermediate_case_in_the_same_way:
  fixes closer :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and governed :: "'h \<Rightarrow> bool"
    and modest dishonor :: "'h"
  assumes "closer modest dishonor"
    "governed dishonor"
    "\<forall> a b. closer a b \<longrightarrow> governed b \<longrightarrow> governed a"
  shows "governed modest"
  using assms by blast

lemma a_modest_honor_can_admit_moderation_while_falling_outside_the_specific_matter_aristotle_assigns_to_magnanimity:
  fixes measured great matterOfMagnanimity :: "'h \<Rightarrow> bool"
    and modest :: "'h"
  assumes "measured modest"
    "\<not> great modest"
    "\<forall> h. matterOfMagnanimity h \<longrightarrow> great h"
  shows "\<exists> h. measured h \<and> \<not> matterOfMagnanimity h"
  by (rule moderation_about_an_ordinary_honor_falls_outside_the_specific_matter_of_magnanimity[where modestHonor=modest and great=great]) (use assms in auto)+

lemma one_description_of_honor_can_cover_two_instances_with_unequal_difficulty_of_rational_use:
  fixes honor :: "'h \<Rightarrow> bool"
    and difficulty :: "'h \<Rightarrow> nat"
    and greater lesser :: "'h"
  assumes "honor greater \<and> honor lesser"
    "difficulty lesser < difficulty greater"
  shows "(honor greater \<and> honor lesser) \<and> difficulty lesser \<noteq> difficulty greater"
  using assms by auto

lemma ordinary_external_goods_can_pose_a_real_difficulty_of_use_even_where_a_mild_passion_presents_little_difficulty:
  fixes ordinary appreciablyDifficult :: "'m \<Rightarrow> bool"
    and externalGood mildMovement :: "'m"
  assumes "ordinary externalGood \<and> appreciablyDifficult externalGood"
    "ordinary mildMovement \<and> \<not> appreciablyDifficult mildMovement"
  shows "\<not> (\<forall> a b. ordinary a \<longrightarrow> ordinary b \<longrightarrow> appreciablyDifficult a \<longrightarrow> appreciablyDifficult b)"
  using assms by blast

lemma a_great_human_honor_can_manifest_virtue_without_being_an_adequate_repayment_for_it:
  fixes manifestsVirtue fullyRepaysVirtue :: "'a \<Rightarrow> bool"
    and greatHonor :: "'a"
  assumes "manifestsVirtue greatHonor"
    "\<not> fullyRepaysVirtue greatHonor"
  shows "\<not> (\<forall> a. manifestsVirtue a \<longrightarrow> fullyRepaysVirtue a)"
  by (rule a_visible_sign_can_make_virtue_known_without_being_its_adequate_reward[where bodilyHonor=greatHonor]) (use assms in auto)+

end
