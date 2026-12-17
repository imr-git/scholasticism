theory The_Mean_In_Great_Things_And_The_Connection_Of_Virtuous_Habits_Disputed
  imports The_Great_Deed_And_The_Honor_Given_For_It_Disputed
begin

lemma calling_the_greatest_undertaking_an_extreme_excludes_a_mean_only_if_both_comparisons_use_one_scale:
  fixes greatInObject exceedsMeasure virtuous :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "greatInObject act"
    "\<forall> a. greatInObject a \<longrightarrow> exceedsMeasure a"
    "\<forall> a. virtuous a \<longrightarrow> \<not> exceedsMeasure a"
  shows "\<not> virtuous act"
  using assms by blast

lemma the_connection_of_habits_does_not_yield_universal_actual_performance_of_great_works:
  fixes virtuous undertakesGreatWorks :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "virtuous person"
    "\<not> undertakesGreatWorks person"
  shows "\<not> (\<forall> p. virtuous p \<longrightarrow> undertakesGreatWorks p)"
  using assms by blast

lemma a_reported_bodily_accompaniment_excludes_a_mental_habit_only_if_the_two_descriptions_are_incompatible:
  fixes hasBodilyAccompaniment qualityOfMind :: "'h \<Rightarrow> bool"
    and magnanimity :: "'h"
  assumes "hasBodilyAccompaniment magnanimity"
    "\<forall> h. hasBodilyAccompaniment h \<longrightarrow> \<not> qualityOfMind h"
  shows "\<not> qualityOfMind magnanimity"
  using assms by blast

lemma the_objection_from_humility_requires_opposite_assessments_of_oneself_under_the_same_respect:
  fixes judgedGreat judgedSmall :: "'r \<Rightarrow> bool"
    and respect :: "'r"
  assumes "judgedGreat respect"
    "\<forall> r. judgedGreat r \<longrightarrow> \<not> judgedSmall r"
  shows "\<not> judgedSmall respect"
  using assms by blast

lemma a_blamed_feature_would_exclude_virtue_if_it_belonged_to_magnanimity_under_the_blamed_description:
  fixes entails :: "'h \<Rightarrow> 'f \<Rightarrow> bool"
    and vicious :: "'f \<Rightarrow> bool"
    and virtue :: "'h \<Rightarrow> bool"
    and magnanimity :: "'h"
    and ingratitude :: "'f"
  assumes "entails magnanimity ingratitude"
    "vicious ingratitude"
    "\<forall> h f. virtue h \<longrightarrow> entails h f \<longrightarrow> \<not> vicious f"
  shows "\<not> virtue magnanimity"
  using assms by blast

lemma the_praise_in_second_maccabees_is_read_through_the_rational_good_of_a_proportionate_undertaking:
  fixes proportionateToGreatHonor preservesReasonedGood goodAct :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "proportionateToGreatHonor response"
    "\<forall> a. proportionateToGreatHonor a \<longrightarrow> preservesReasonedGood a"
    "\<forall> a. preservesReasonedGood a \<longrightarrow> goodAct a"
  shows "goodAct response"
  by (rule reasoned_measure_in_great_honors_supplies_the_good_of_magnanimity[where proportionateToGreatHonor=proportionateToGreatHonor and preservesReasonedGood=preservesReasonedGood]) (use assms in auto)+

lemma a_great_claim_can_remain_at_the_rational_mean_if_it_equals_what_is_due:
  fixes claim due threshold :: "nat"
  assumes "threshold < claim"
    "claim = due"
  shows "threshold < claim \<and> (\<not> claim < due \<and> \<not> due < claim)"
proof -
  have middle: "\<not> claim < due \<and> \<not> due < claim" by (rule agreement_with_measure[THEN iffD1, OF assms(2)])
  from assms(1) middle show ?thesis by (rule conjI)
qed

lemma the_connection_of_habits_through_prudence_is_compatible_with_the_absence_of_a_present_occasion_for_magnanimity:
  fixes hasPerfect rightEnd :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
    and prudent hasOccasion :: "'p \<Rightarrow> bool"
    and person :: "'p"
    and knownVirtue magnanimity :: "'v"
  assumes "hasPerfect person knownVirtue"
    "\<forall> x v. hasPerfect x v \<longrightarrow> prudent x"
    "\<forall> x. prudent x \<longrightarrow> (\<forall> v. rightEnd x v)"
    "\<forall> x v. prudent x \<longrightarrow> rightEnd x v \<longrightarrow> hasPerfect x v"
    "\<not> hasOccasion person"
  shows "hasPerfect person magnanimity \<and> \<not> hasOccasion person"
proof -
  have habits: "\<forall>v. hasPerfect person v"
    by (rule perfect_moral_virtues_are_connected_through_prudence[where agent=person and v=knownVirtue and prudent=prudent and hasPerfect=hasPerfect and rightEnd=rightEnd]) (use assms in auto)+
  from habits assms(5) show ?thesis by blast
qed

lemma a_correlated_outward_manner_cannot_by_itself_establish_a_settled_disposition:
  fixes reportedManner hasMoralHabit :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "reportedManner person"
    "\<not> hasMoralHabit person"
  shows "\<not> (\<forall> p. reportedManner p \<longrightarrow> hasMoralHabit p)"
  using assms by blast

lemma recognition_of_a_gift_and_recognition_of_a_defect_can_ground_both_magnanimity_and_humility:
  fixes groundsHighEstimate groundsLowEstimate :: "'r \<Rightarrow> bool"
    and gift limitation :: "'r"
  assumes "groundsHighEstimate gift"
    "groundsLowEstimate limitation"
    "gift \<noteq> limitation"
  shows "\<exists> a b. groundsHighEstimate a \<and> groundsLowEstimate b \<and> a \<noteq> b"
  using assms by blast

lemma the_magnanimous_persons_selective_disclosure_can_remain_truthful_while_leaving_an_excellence_unmentioned:
  fixes possessed disclosed :: "'g \<Rightarrow> bool"
    and lesser greater :: "'g"
  assumes "possessed lesser \<and> disclosed lesser"
    "possessed greater \<and> \<not> disclosed greater"
    "\<forall> g. disclosed g \<longrightarrow> possessed g"
  shows "(\<forall> g. disclosed g \<longrightarrow> possessed g) \<and> (\<exists> g. disclosed g) \<and> (\<exists> g. possessed g \<and> \<not> disclosed g)"
  by (rule truthful_reticence_is_compatible_with_undisclosed_excellence[where lesser=lesser and greater=greater]) (use assms in auto)+

lemma working_with_every_virtue_excludes_a_special_matter_only_if_indirect_connections_count_as_direct_operations:
  fixes worksInEveryMatter hasSpecialMatter :: "'v \<Rightarrow> bool"
    and magnanimity :: "'v"
  assumes "worksInEveryMatter magnanimity"
    "\<forall> v. worksInEveryMatter v \<longrightarrow> \<not> hasSpecialMatter v"
  shows "\<not> hasSpecialMatter magnanimity"
  using assms by blast

lemma the_attribution_of_acts_of_several_virtues_excludes_a_special_virtue_only_if_every_attribution_is_under_the_same_description:
  fixes associatedWithManyActs special :: "'v \<Rightarrow> bool"
    and magnanimity :: "'v"
  assumes "associatedWithManyActs magnanimity"
    "\<forall> v. associatedWithManyActs v \<longrightarrow> \<not> special v"
  shows "\<not> special magnanimity"
  using assms by blast

lemma the_image_of_an_ornament_does_not_establish_that_the_virtue_itself_is_universal_without_a_further_premise:
  fixes adornsAll general :: "'v \<Rightarrow> bool"
    and magnanimity :: "'v"
  assumes "adornsAll magnanimity"
    "\<forall> v. adornsAll v \<longrightarrow> general v"
  shows "general magnanimity"
  using assms by blast

lemma a_virtue_with_a_defined_matter_can_relate_indirectly_to_many_virtues_through_the_honors_they_receive:
  fixes honoredBy :: "'v \<Rightarrow> 'h \<Rightarrow> bool"
    and matter :: "'h \<Rightarrow> bool"
    and indirectlyConcerns :: "'v \<Rightarrow> bool"
  assumes "\<forall> v. \<exists> h. honoredBy v h"
    "\<forall> v h. honoredBy v h \<longrightarrow> matter h"
    "\<forall> v h. honoredBy v h \<longrightarrow> matter h \<longrightarrow> indirectlyConcerns v"
  shows "\<forall> v. indirectlyConcerns v"
  by (rule a_special_virtue_about_honor_can_relate_to_all_virtues_indirectly[where honoredBy=honoredBy and matterOfMagnanimity=matter]) (use assms in auto)+

lemma a_great_work_of_any_virtue_can_fall_within_magnanimitys_concern_through_the_honor_it_deserves:
  fixes greatDeed :: "'a \<Rightarrow> bool"
    and deserves :: "'a \<Rightarrow> 'h \<Rightarrow> bool"
    and greatHonor :: "'h \<Rightarrow> bool"
    and concernsMagnanimity :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "greatDeed deed"
    "\<forall> a. greatDeed a \<longrightarrow> (\<exists> h. deserves a h \<and> greatHonor h)"
    "\<forall> a h. deserves a h \<longrightarrow> greatHonor h \<longrightarrow> concernsMagnanimity a"
  shows "concernsMagnanimity deed"
  using assms by blast

lemma readiness_to_benefit_another_can_belong_to_more_than_one_virtue_under_different_aspects:
  fixes servesNeighbor manifestsExcellence relatedToCharity relatedToMagnanimity :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "servesNeighbor gift"
    "manifestsExcellence gift"
    "\<forall> a. servesNeighbor a \<longrightarrow> relatedToCharity a"
    "\<forall> a. manifestsExcellence a \<longrightarrow> relatedToMagnanimity a"
  shows "relatedToCharity gift \<and> relatedToMagnanimity gift"
  using assms by blast

lemma the_excellence_of_scale_is_an_addition_to_the_good_proper_to_an_acts_own_species:
  fixes excellentInItsKind greatInScale :: "'a \<Rightarrow> bool"
    and modestAct :: "'a"
  assumes "excellentInItsKind modestAct"
    "\<not> greatInScale modestAct"
  shows "\<not> (\<forall> a. excellentInItsKind a \<longrightarrow> greatInScale a)"
  using assms by blast

end
