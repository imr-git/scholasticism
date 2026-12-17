theory Charity_And_Public_Peace
  imports Charity_And_Schism
begin

lemma authority_and_cause_do_not_compensate_for_a_wrong_intention:
  fixes publicAuthority justCause rightIntention meetsConditions :: "'a \<Rightarrow> bool"
    and caseUnderReview :: "'a"
  assumes "publicAuthority caseUnderReview"
    "justCause caseUnderReview"
    "\<not> rightIntention caseUnderReview"
    "\<forall> a. meetsConditions a \<longrightarrow> rightIntention a"
  shows "publicAuthority caseUnderReview \<and> justCause caseUnderReview \<and> \<not> meetsConditions caseUnderReview"
  using assms by blast

lemma a_role_can_exclude_an_act_on_account_of_its_own_office:
  fixes holdsOffice :: "'p \<Rightarrow> bool"
    and incompatibleWithOffice :: "'a \<Rightarrow> bool"
    and permittedInOffice :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and minister :: "'p"
    and deed :: "'a"
  assumes "holdsOffice minister"
    "incompatibleWithOffice deed"
    "\<forall> p a. holdsOffice p \<longrightarrow> permittedInOffice p a \<longrightarrow> \<not> incompatibleWithOffice a"
  shows "\<not> permittedInOffice minister deed"
  using assms by blast

lemma a_promise_to_an_opponent_still_binds:
  fixes opponent promiseMade pledgeBinds :: "'p \<Rightarrow> bool"
    and other :: "'p"
  assumes "opponent other"
    "promiseMade other"
    "\<forall> p. promiseMade p \<longrightarrow> pledgeBinds p"
  shows "\<exists> p. opponent p \<and> pledgeBinds p"
  using assms by blast

lemma a_necessity_exception_ceases_when_its_condition_ceases:
  fixes urgent exceptionApplies :: "'s \<Rightarrow> bool"
    and afterNeed :: "'s"
  assumes "\<not> urgent afterNeed"
    "\<forall> s. exceptionApplies s \<longrightarrow> urgent s"
  shows "\<not> exceptionApplies afterNeed"
  using assms by blast

end
