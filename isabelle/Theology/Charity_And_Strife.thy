theory Charity_And_Strife
  imports Charity_And_Public_Peace
begin

lemma a_common_outward_description_does_not_identify_each_partys_intention:
  fixes involved intendsUnjustInjury :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "involved person"
    "\<not> intendsUnjustInjury person"
  shows "\<not> (\<forall> p. involved p \<longrightarrow> intendsUnjustInjury p)"
  using assms by blast

lemma a_desire_for_retaliation_can_explain_quarreling:
  fixes angry seeksRetaliation proneToStrife :: "'a \<Rightarrow> bool"
    and agent :: "'a"
  assumes "angry agent"
    "\<forall> p. angry p \<longrightarrow> seeksRetaliation p"
    "\<forall> p. seeksRetaliation p \<longrightarrow> proneToStrife p"
  shows "proneToStrife agent"
  using assms by blast

end
