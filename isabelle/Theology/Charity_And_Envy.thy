theory Charity_And_Envy
  imports Charity_And_Acedia
begin

lemma anothers_excellence_can_be_seen_as_a_loss_of_ones_own_standing:
  fixes neighborGood appearsToReduceStanding causeOfSorrow :: "'g \<Rightarrow> bool"
    and distinction :: "'g"
  assumes "neighborGood distinction"
    "appearsToReduceStanding distinction"
    "\<forall> g. appearsToReduceStanding g \<longrightarrow> causeOfSorrow g"
  shows "\<exists> g. neighborGood g \<and> causeOfSorrow g"
  using assms by blast

lemma sorrow_at_someones_dangerous_power_need_not_be_envy:
  fixes fearsHarm resentsExcellence envious :: "'a \<Rightarrow> bool"
    and concern :: "'a"
  assumes "fearsHarm concern"
    "\<not> resentsExcellence concern"
    "\<forall> a. envious a \<longrightarrow> resentsExcellence a"
  shows "fearsHarm concern \<and> \<not> envious concern"
  using assms by blast

lemma envy_and_charitys_joy_have_opposed_objects_of_response:
  fixes grievesAt rejoicesAt :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and envious charitable :: "'a"
    and neighborGood :: "'g"
  assumes "grievesAt envious neighborGood"
    "rejoicesAt charitable neighborGood"
    "\<forall> a g. grievesAt a g \<longrightarrow> \<not> rejoicesAt a g"
  shows "envious \<noteq> charitable"
  using assms by metis

lemma envy_can_generate_actions_aimed_at_escaping_its_sorrow:
  fixes causesSorrow :: "'v \<Rightarrow> bool"
    and seeksEscapeFrom :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and motivates :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and envy :: "'v"
    and furtherAct :: "'a"
  assumes "causesSorrow envy"
    "seeksEscapeFrom furtherAct envy"
    "\<forall> v a. causesSorrow v \<longrightarrow> seeksEscapeFrom a v \<longrightarrow> motivates v a"
  shows "\<exists> a. motivates envy a"
  using assms by (rule avoidance_of_an_oppressive_sorrow_can_generate_a_further_fault)

end
