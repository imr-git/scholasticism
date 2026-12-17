theory Affability_And_Debt
  imports Understatement_And_Truth
begin

lemma fitting_speech_and_conduct_supply_a_distinctive_social_good:
  fixes fitsCompany ordersCommonLife goodAsInteraction :: "'a \<Rightarrow> bool"
    and exchange :: "'a"
  assumes "fitsCompany exchange"
    "\<forall> a. fitsCompany a \<longrightarrow> ordersCommonLife a"
    "\<forall> a. ordersCommonLife a \<longrightarrow> goodAsInteraction a"
  shows "goodAsInteraction exchange"
  using assms by blast

lemma courtesy_can_be_owed_without_a_legal_duty_or_a_prior_benefit:
  fixes dueByHonesty legallyOwed returnsPriorFavor :: "'a \<Rightarrow> bool"
    and greeting :: "'a"
  assumes "dueByHonesty greeting"
    "\<not> legallyOwed greeting \<and> \<not> returnsPriorFavor greeting"
  shows "\<exists> a. dueByHonesty a \<and> \<not> legallyOwed a \<and> \<not> returnsPriorFavor a"
  using assms by blast

end
