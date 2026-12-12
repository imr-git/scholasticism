theory Justice_And_Proportion
  imports Justice_And_Judgment
begin

lemma distribution_and_exchange_have_different_directions_between_part_and_whole:
  fixes origin :: "'r \<Rightarrow> 'g"
    and distribution exchange :: "'r"
    and commonStock privateHolding :: "'g"
  assumes "origin distribution = commonStock"
    "origin exchange = privateHolding"
    "commonStock \<noteq> privateHolding"
  shows "distribution \<noteq> exchange"
  using assms by metis

definition proportionate_shares :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "proportionate_shares weightA weightB shareA shareB \<longleftrightarrow>
    shareA * weightB = shareB * weightA"

lemma proportionate_distribution_and_equalizing_repayment_use_different_measures:
  "proportionate_shares 2 1 4 2 \<and> \<not> meets_due 4 2 \<and>
    meets_due 5 (6 - 1) \<and> meets_due 5 (4 + 1)"
  by (simp add: proportionate_shares_def meets_due_def)

lemma the_same_external_good_can_be_distributed_or_exchanged:
  fixes goodIn :: "'a \<Rightarrow> 'g"
    and relation :: "'a \<Rightarrow> 'r"
    and distribution exchange :: "'a"
  assumes "goodIn distribution = goodIn exchange"
    "relation distribution \<noteq> relation exchange"
  shows "\<not> (\<forall> x y. goodIn x = goodIn y \<longrightarrow> relation x = relation y)"
  using assms by blast

lemma different_things_can_be_equalized_in_exchange_by_a_common_measure:
  fixes valueInMoney :: "'g \<Rightarrow> 'm"
    and first second :: "'g"
  assumes "first \<noteq> second"
    "valueInMoney first = valueInMoney second"
  shows "\<not> (\<forall> a b. valueInMoney a = valueInMoney b \<longrightarrow> a = b)"
  using assms by blast

end
