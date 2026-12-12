theory Moral_Identity_And_The_Accumulation_Of_Lesser_Faults
  imports Habituation_The_Removed_Support_And_The_Occasion_Of_Pride
begin

lemma augustines_warning_about_many_neglected_faults_has_a_plural_subject_whose_effect_need_not_belong_to_each_single_fault:
  fixes fault :: "'a"
    and inSeries killsAlone :: "'a \<Rightarrow> bool"
    and neglected fatalCourse :: "bool"
  assumes "inSeries fault"
    "\<not> killsAlone fault"
    "neglected"
    "neglected \<longrightarrow> fatalCourse"
  shows "(fatalCourse \<and> \<not> killsAlone fault) \<and> \<not> (\<forall> a. inSeries a \<longrightarrow> killsAlone a)"
  using assms by blast

lemma treating_a_series_as_a_disposition_preserves_the_difference_between_the_warning_and_an_identity_of_acts:
  fixes earlier later :: "'a"
    and retains turns :: "'a \<Rightarrow> bool"
    and prepares :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "retains earlier"
    "turns later"
    "\<forall> a. retains a \<longrightarrow> \<not> turns a"
    "prepares earlier later"
  shows "(prepares earlier later \<and> earlier \<noteq> later) \<and> \<not> turns earlier"
  using assms by metis

lemma a_single_natural_movement_can_span_two_times_with_different_attributions_of_consent:
  fixes before after :: "'t"
    and motion :: "'t \<Rightarrow> 'm"
    and consent :: "'t \<Rightarrow> bool"
  assumes "motion before = motion after"
    "\<not> consent before \<and> consent after"
  shows "(motion before = motion after \<and> before \<noteq> after) \<and> \<not> (\<forall> s t. motion s = motion t \<longrightarrow> (consent s \<longleftrightarrow> consent t))"
  using assms by metis

lemma the_later_act_of_rational_consent_cannot_be_identical_with_the_earlier_sensory_motion_lacking_consent:
  fixes movement approval :: "'a"
    and consents grave :: "'a \<Rightarrow> bool"
  assumes "\<not> consents movement"
    "consents approval"
    "\<forall> a. consents a \<longrightarrow> grave a"
  shows "movement \<noteq> approval \<and> grave approval"
  using assms by metis

lemma the_same_disease_can_persist_after_the_loss_of_its_former_curability:
  fixes first last :: "'t"
    and ailment :: "'d"
    and curable :: "'d \<Rightarrow> 't \<Rightarrow> bool"
  assumes "curable ailment first"
    "\<not> curable ailment last"
  shows "first \<noteq> last \<and> (\<exists> d. curable d first \<and> \<not> curable d last)"
  using assms by metis

lemma a_persistent_ailment_and_a_completed_act_differ_about_the_availability_of_the_original_bearer_at_a_later_time:
  fixes disease act :: "'x"
    and laterPresent canChangeLater :: "'x \<Rightarrow> bool"
  assumes "laterPresent disease"
    "\<not> laterPresent act"
    "\<forall> x. canChangeLater x \<longrightarrow> laterPresent x"
  shows "(laterPresent disease \<and> \<not> canChangeLater act) \<and> disease \<noteq> act"
  using assms by metis

lemma treating_every_disposition_as_an_earlier_stage_of_the_habit_it_prepares_would_make_preparation_sufficient_for_conversion:
  fixes disposition habit :: "'x"
    and prepares canBecome :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
  assumes "prepares disposition habit"
    "\<forall> x y. prepares x y \<longrightarrow> canBecome x y"
  shows "canBecome disposition habit"
  using assms by blast

lemma growth_of_incomplete_knowledge_within_one_species_and_preparation_for_a_form_of_another_kind_support_different_inferences:
  fixes rudiment science quality form :: "'x"
    and kind :: "'x \<Rightarrow> 'k"
    and prepares :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
  assumes "kind rudiment = kind science"
    "kind quality \<noteq> kind form"
    "prepares quality form"
  shows "(kind rudiment = kind science \<and> prepares quality form) \<and> \<not> (\<forall> x y. prepares x y \<longrightarrow> kind x = kind y)"
  using assms by blast

lemma the_temporal_debt_of_a_lesser_fault_cannot_itself_have_the_enduring_duration_used_to_characterize_mortal_fault:
  fixes lesser greater :: "'d"
    and temporal enduring :: "'d \<Rightarrow> bool"
  assumes "temporal lesser"
    "enduring greater"
    "\<forall> d. temporal d \<longrightarrow> \<not> enduring d"
  shows "lesser \<noteq> greater \<and> \<not> enduring lesser"
  using assms by metis

lemma a_continuous_external_course_can_contain_distinct_moral_acts_and_a_collection_of_end_preserving_acts_lacks_an_act_of_aversion:
  fixes first last :: "'a"
    and course :: "'a \<Rightarrow> 'k"
    and turns retains included :: "'a \<Rightarrow> bool"
  assumes "course first = course last"
    "included first"
    "turns last"
    "\<forall> a. included a \<longrightarrow> retains a"
    "\<forall> a. retains a \<longrightarrow> \<not> turns a"
  shows "(course first = course last \<and> first \<noteq> last) \<and> (\<not> (\<exists> a. included a \<and> turns a)) \<and> \<not> included last"
proof -
 note n = aggregation_alone_cannot_supply_aversion_from_the_end[where present=included and retainsEnd=retains and aversion=turns, OF assms(4,5)]
 from n assms(1-3) show ?thesis by metis
qed

end
