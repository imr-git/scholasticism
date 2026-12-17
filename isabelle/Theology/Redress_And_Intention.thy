theory Redress_And_Intention
  imports Ingratitude_And_Return
begin

lemma making_anothers_suffering_the_end_of_redress_conflicts_with_charity:
  fixes restsInAnothersSuffering opposedToCharity licit :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "restsInAnothersSuffering act"
    "\<forall> a. restsInAnothersSuffering a \<longrightarrow> opposedToCharity a"
    "\<forall> a. licit a \<longrightarrow> \<not> opposedToCharity a"
  shows "\<not> licit act"
  using assms by blast

lemma the_general_inclination_to_resist_wrong_requires_measure:
  fixes resistsInjury measured wellOrderedResponse :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "resistsInjury response"
    "measured response"
    "\<forall> a. resistsInjury a \<longrightarrow> measured a \<longrightarrow> wellOrderedResponse a"
  shows "wellOrderedResponse response"
  using assms by blast

lemma the_argued_deterrent_effect_depends_on_what_the_agent_values:
  fixes effectivelyDeters prefersAvoidingLoss :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "\<forall> a. effectivelyDeters a \<longrightarrow> prefersAvoidingLoss a"
    "\<not> prefersAvoidingLoss response"
  shows "\<not> effectivelyDeters response"
  using assms by blast

lemma a_medicinal_hardship_does_not_alone_establish_personal_culpability:
  fixes medicinal presupposesOwnFault punitiveInStrictSense :: "'a \<Rightarrow> bool"
    and trial :: "'a"
  assumes "medicinal trial"
    "\<not> presupposesOwnFault trial"
    "\<forall> a. punitiveInStrictSense a \<longrightarrow> presupposesOwnFault a"
  shows "\<exists> a. medicinal a \<and> \<not> punitiveInStrictSense a"
  using assms by blast

end
