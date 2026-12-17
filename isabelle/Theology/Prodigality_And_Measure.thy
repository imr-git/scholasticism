theory Prodigality_And_Measure
  imports Avarice_And_Wealth
begin

lemma a_fixed_stock_links_excess_outflow_and_deficient_retention:
  fixes stock properGiving actualGiving :: nat
  assumes "actualGiving \<le> stock" "properGiving < actualGiving"
  shows "stock - actualGiving < stock - properGiving" using assms by arith

lemma failure_of_the_mean_in_giving_is_a_defect_even_on_the_side_of_excess:
  fixes givesBeyondMeasure respectsMean virtuousGiving :: "'a \<Rightarrow> bool"
    and excess :: "'a"
  assumes "givesBeyondMeasure excess"
    "\<forall> a. givesBeyondMeasure a \<longrightarrow> \<not> respectsMean a"
    "\<forall> a. virtuousGiving a \<longrightarrow> respectsMean a"
  shows "\<not> virtuousGiving excess"
  using assms by blast

lemma giving_beyond_measure_can_still_help_a_recipient:
  fixes givesBeyondMeasure relievesNeed benefitsAnother :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "givesBeyondMeasure gift"
    "relievesNeed gift"
    "\<forall> a. relievesNeed a \<longrightarrow> benefitsAnother a"
  shows "\<exists> a. givesBeyondMeasure a \<and> benefitsAnother a"
  using assms by blast

end
