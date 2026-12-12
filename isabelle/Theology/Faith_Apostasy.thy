theory Faith_Apostasy
  imports Faith_Heresy
begin

lemma withdrawal_from_a_special_vow_need_not_remove_faith:
  fixes abandonedVow retainsFaith :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "abandonedVow person"
    "retainsFaith person"
  shows "\<not> (\<forall> x. abandonedVow x \<longrightarrow> \<not> retainsFaith x)"
  using assms by blast

lemma confessional_departure_is_distinct_from_a_judicial_sentence:
  fixes departed publiclyJudged judicialConsequence :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "departed person"
    "\<not> publiclyJudged person"
    "\<forall> x. judicialConsequence x \<longrightarrow> publiclyJudged x"
  shows "departed person \<and> \<not> judicialConsequence person"
  using assms by blast

end
