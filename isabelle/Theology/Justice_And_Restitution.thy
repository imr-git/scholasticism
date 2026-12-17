theory Justice_And_Restitution
  imports Justice_And_Proportion
begin

lemma restoring_the_shortfall_reestablishes_equality:
  fixes due held :: nat
  assumes "held \<le> due"
  shows "meets_due due (held + (due - held))"
  using assms unfolding meets_due_def by simp

lemma an_outstanding_unjust_deprivation_conflicts_with_preserving_justice:
  fixes unresolvedWrong preservedJustice meetsRequirement :: "'s \<Rightarrow> bool"
    and state :: "'s"
  assumes "unresolvedWrong state"
    "\<forall> s. unresolvedWrong s \<longrightarrow> \<not> preservedJustice s"
    "\<forall> s. meetsRequirement s \<longrightarrow> preservedJustice s"
  shows "\<not> meetsRequirement state"
  using assms by blast

lemma repair_of_a_fixed_shortfall_determines_the_restitution_before_any_penalty:
  fixes due held paid :: nat
  assumes shortfall: "held \<le> due" and repaired: "meets_due due (held + paid)"
  shows "paid = due - held"
proof -
  have exact_return: "meets_due due (held + (due - held))"
    using shortfall by (rule restoring_the_shortfall_reestablishes_equality)
  have "held + paid = held + (due - held)"
    using repaired exact_return by (rule two_equal_performances_of_one_debt_have_the_same_external_measure)
  thus ?thesis by simp
qed

lemma an_uncertain_gain_need_not_have_the_value_of_actual_possession:
  fixes opportunity paysOut :: "'s \<Rightarrow> bool"
    and contingency :: "'s"
  assumes "opportunity contingency"
    "\<not> paysOut contingency"
  shows "\<not> (\<forall> s. opportunity s \<longrightarrow> paysOut s)"
  using assms by blast

lemma restitution_to_an_unrelated_person_can_leave_the_injured_party_short:
  fixes injured paid :: "'p \<Rightarrow> bool"
    and creditor thirdParty :: "'p"
  assumes "injured creditor"
    "paid thirdParty"
    "\<not> paid creditor"
  shows "(\<exists> p. paid p) \<and> \<not> (\<forall> p. injured p \<longrightarrow> paid p)"
  using assms by blast

lemma innocent_receipt_and_continuing_possession_are_distinct_grounds:
  fixes holdsAnother wronglyReceived owesReturn :: "'p \<Rightarrow> bool"
    and depositary :: "'p"
  assumes "holdsAnother depositary"
    "\<not> wronglyReceived depositary"
    "\<forall> p. holdsAnother p \<longrightarrow> owesReturn p"
  shows "owesReturn depositary \<and> \<not> wronglyReceived depositary"
  using assms by blast

lemma mere_advice_does_not_supply_effective_causation_in_every_case:
  fixes advised effectivelyCaused owesOnCausalGround :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "advised person"
    "\<not> effectivelyCaused person"
    "\<forall> p. owesOnCausalGround p \<longrightarrow> effectivelyCaused p"
  shows "advised person \<and> \<not> owesOnCausalGround person"
  using assms by blast

lemma delay_without_the_owners_consent_can_continue_a_deprivation:
  fixes returnDue returned authorizedDelay justifiedRetention :: "'g \<Rightarrow> bool"
    and thing :: "'g"
  assumes "returnDue thing"
    "\<not> returned thing"
    "\<not> authorizedDelay thing"
    "\<forall> g. returnDue g \<longrightarrow> justifiedRetention g \<longrightarrow> returned g \<or> authorizedDelay g"
  shows "\<not> justifiedRetention thing"
  using assms by blast

end
