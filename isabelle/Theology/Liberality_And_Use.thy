theory Liberality_And_Use
  imports Contention_And_Company
begin

lemma external_goods_admit_both_good_and_bad_uses:
  fixes uses :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and goodUse :: "'a \<Rightarrow> bool"
    and wealth :: "'g"
    and giving hoarding :: "'a"
  assumes "uses giving wealth \<and> uses hoarding wealth"
    "goodUse giving \<and> \<not> goodUse hoarding"
  shows "\<exists> g a c. uses a g \<and> uses c g \<and> goodUse a \<and> \<not> goodUse c"
  using assms by blast

lemma what_can_be_transferred_to_another_enters_the_matter_of_liberality:
  fixes ownedTransferable countsAsWealth matterOfLiberality :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "ownedTransferable good"
    "\<forall> g. ownedTransferable g \<longrightarrow> countsAsWealth g"
    "\<forall> g. countsAsWealth g \<longrightarrow> matterOfLiberality g"
  shows "matterOfLiberality good"
  using assms by blast

lemma the_proper_act_toward_wealth_as_an_instrument_concerns_its_use:
  fixes isWealth instrumentalGood orderedToUse :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. isWealth g \<longrightarrow> instrumentalGood g"
    "\<forall> g. instrumentalGood g \<longrightarrow> orderedToUse g"
  shows "\<forall> g. isWealth g \<longrightarrow> orderedToUse g"
  using assms by blast

lemma giving_and_personal_spending_both_put_wealth_to_use:
  fixes spends benefitsAnother :: "'a \<Rightarrow> bool"
    and gift personalUse :: "'a"
  assumes "spends gift \<and> spends personalUse"
    "benefitsAnother gift \<and> \<not> benefitsAnother personalUse"
  shows "(\<exists> a. spends a \<and> benefitsAnother a) \<and> (\<exists> a. spends a \<and> \<not> benefitsAnother a)"
  using assms by blast

lemma a_free_gift_of_ones_own_differs_from_returning_the_recipients_due:
  fixes fromOwnProperty alreadyOwed strictRepayment :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "fromOwnProperty gift"
    "\<not> alreadyOwed gift"
    "\<forall> a. strictRepayment a \<longrightarrow> alreadyOwed a"
  shows "\<exists> a. fromOwnProperty a \<and> \<not> strictRepayment a"
  using assms by blast

lemma broad_secondary_usefulness_does_not_alone_determine_a_virtues_rank:
  fixes moreWidelyUseful higherByProperGood :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and liberal other :: "'v"
  assumes "moreWidelyUseful liberal other"
    "higherByProperGood other liberal"
    "\<forall> a c. higherByProperGood a c \<longrightarrow> \<not> higherByProperGood c a"
  shows "\<not> (\<forall> a c. moreWidelyUseful a c \<longrightarrow> higherByProperGood a c)"
  using assms by blast

end
