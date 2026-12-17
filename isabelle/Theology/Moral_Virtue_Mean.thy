theory Moral_Virtue_Mean
  imports Moral_Virtue_Origins
begin

lemma agreement_with_measure:
  fixes actual due :: nat
  shows "actual = due \<longleftrightarrow> \<not> actual < due \<and> \<not> due < actual"
  by auto

lemma the_person_relative_mean_can_vary:
  fixes due :: "'a \<Rightarrow> 'm"
    and a b :: "'a"
  assumes "due a \<noteq> due b"
  shows "\<not> (\<exists> m. due a = m \<and> due b = m)"
  using assms by metis

lemma the_same_rule_measures_reason_and_appetite_differently:
  fixes reality practicalJudgment appetitiveResponse :: "'d"
  assumes "practicalJudgment = reality"
    "appetitiveResponse = practicalJudgment"
  shows "appetitiveResponse = reality"
  using assms by metis

lemma the_divine_measure_admits_no_excess_in_love:
  fixes actOfCharity fallsShort exceeds :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. actOfCharity a \<longrightarrow> fallsShort a"
    "\<forall> a. fallsShort a \<longrightarrow> \<not> exceeds a"
  shows "\<not> (\<exists> a. actOfCharity a \<and> exceeds a)"
  using assms by blast

end
