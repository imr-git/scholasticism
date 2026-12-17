theory Sobriety_And_Reason
  imports Gluttony_And_Measure
begin

lemma sobriety_in_its_special_sense_is_limited_by_the_drinks_capacity_to_impair:
  fixes drink mayIntoxicate specialMatter :: "'g \<Rightarrow> bool"
    and water :: "'g"
  assumes "drink water"
    "\<not> mayIntoxicate water"
    "\<forall> g. specialMatter g \<longrightarrow> mayIntoxicate g"
  shows "\<exists> g. drink g \<and> \<not> specialMatter g"
  using assms by blast

lemma an_impediment_to_reason_distinguishes_the_office_of_sobriety:
  fixes intoxicates canImpedeReason warrantsSpecialModeration :: "'g \<Rightarrow> bool"
    and drink :: "'g"
  assumes "intoxicates drink"
    "\<forall> g. intoxicates g \<longrightarrow> canImpedeReason g"
    "\<forall> g. canImpedeReason g \<longrightarrow> warrantsSpecialModeration g"
  shows "warrantsSpecialModeration drink"
  using assms by blast

lemma a_duty_created_by_a_vow_can_change_the_evaluation_of_drinking_wine:
  fixes usesWine violatesVow permissible :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "usesWine act"
    "violatesVow act"
    "\<forall> a. violatesVow a \<longrightarrow> \<not> permissible a"
  shows "\<exists> a. usesWine a \<and> \<not> permissible a"
  using assms by blast

lemma an_office_requiring_clear_judgment_gives_a_distinct_reason_for_sobriety:
  fixes responsibleForJudgment needsClarity particularReasonForSobriety :: "'p \<Rightarrow> bool"
    and officeholder :: "'p"
  assumes "responsibleForJudgment officeholder"
    "\<forall> p. responsibleForJudgment p \<longrightarrow> needsClarity p"
    "\<forall> p. needsClarity p \<longrightarrow> particularReasonForSobriety p"
  shows "particularReasonForSobriety officeholder"
  using assms by blast

end
