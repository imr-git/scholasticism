theory Justice_In_Exchange
  imports Justice_And_Cursing
begin

lemma the_buyers_special_advantage_is_distinct_from_a_loss_suffered_by_the_seller:
  fixes buyerBenefit sellerLoss chargeableOnLoss :: "'g \<Rightarrow> bool"
    and extra :: "'g"
  assumes "buyerBenefit extra"
    "\<not> sellerLoss extra"
    "\<forall> g. chargeableOnLoss g \<longrightarrow> sellerLoss g"
  shows "buyerBenefit extra \<and> \<not> chargeableOnLoss extra"
  using assms by blast

lemma an_unknown_defect_can_become_a_duty_of_compensation_when_discovered:
  fixes knowsDefect buyerLost owesRepair :: "'s \<Rightarrow> bool"
    and before after :: "'s"
  assumes "\<not> knowsDefect before"
    "knowsDefect after"
    "buyerLost after"
    "\<forall> s. knowsDefect s \<longrightarrow> buyerLost s \<longrightarrow> owesRepair s"
  shows "before \<noteq> after \<and> owesRepair after"
  using assms by metis

lemma an_undisclosed_dangerous_defect_can_deprive_the_buyer_of_a_safe_choice:
  fixes dangerous buyerUnaware disclosureDue :: "'g \<Rightarrow> bool"
    and article :: "'g"
  assumes "dangerous article"
    "buyerUnaware article"
    "\<forall> g. dangerous g \<longrightarrow> buyerUnaware g \<longrightarrow> disclosureDue g"
  shows "disclosureDue article"
  using assms by blast

lemma a_traders_gain_can_be_ordered_to_support_or_public_service:
  fixes seeksProfit servesCommunity treatsProfitAsUltimate :: "'a \<Rightarrow> bool"
    and trade :: "'a"
  assumes "seeksProfit trade"
    "servesCommunity trade"
    "\<not> treatsProfitAsUltimate trade"
  shows "\<exists> a. seeksProfit a \<and> servesCommunity a \<and> \<not> treatsProfitAsUltimate a"
  using assms by blast

end
