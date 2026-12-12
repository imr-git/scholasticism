theory Ambition_And_Honor
  imports Presumption_And_Capacity
begin

lemma a_deserved_honor_can_still_be_desired_under_an_improper_end:
  fixes fittingDesert seeksAsFinalEnd dulyOrdered :: "'a \<Rightarrow> bool"
    and honor :: "'a"
  assumes "fittingDesert honor"
    "seeksAsFinalEnd honor"
    "\<forall> a. dulyOrdered a \<longrightarrow> \<not> seeksAsFinalEnd a"
  shows "\<exists> a. fittingDesert a \<and> \<not> dulyOrdered a"
  using assms by blast

lemma an_inordinate_desire_for_honor_excludes_magnanimitys_due_use:
  fixes ambitious measuredInHonor magnanimous :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "ambitious desire"
    "\<forall> a. ambitious a \<longrightarrow> \<not> measuredInHonor a"
    "\<forall> a. magnanimous a \<longrightarrow> measuredInHonor a"
  shows "\<not> magnanimous desire"
  using assms by blast

end
