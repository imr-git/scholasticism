theory Causal_Responsibility_And_The_Time_Of_Restitution_Disputed
  imports The_Creditor_The_Custodian_And_Their_Claims_Disputed
begin

lemma classifying_restitution_solely_as_a_penalty_for_personal_receipt_would_exclude_every_other_ground:
  fixes received liable culpable :: "'p \<Rightarrow> bool"
    and otherPerson :: "'p"
  assumes "\<not> received otherPerson"
    "\<forall> p. liable p \<longrightarrow> culpable p"
    "\<forall> p. culpable p \<longrightarrow> received p"
  shows "\<not> liable otherPerson"
  using assms by blast

lemma requiring_a_full_independent_payment_from_each_contributor_would_overcompensate_a_single_positive_loss:
  fixes loss :: "'a \<Rightarrow> nat"
    and dispute :: "'a"
  assumes "0 < loss dispute"
  shows "loss dispute < loss dispute + loss dispute"
  using assms by arith

lemma liability_for_every_omission_regardless_of_the_persons_duty_would_include_acts_outside_that_duty:
  fixes omitted dutyToIntervene owesForOmission :: "'p \<Rightarrow> bool"
    and bystander :: "'p"
  assumes "omitted bystander \<and> \<not> dutyToIntervene bystander"
    "\<forall> p. owesForOmission p \<longrightarrow> dutyToIntervene p"
  shows "omitted bystander \<and> \<not> owesForOmission bystander"
  using assms by blast

lemma romans_ones_attribution_to_consenters_extends_moral_responsibility_beyond_personal_execution:
  fixes causalConsent morallyResponsible owesRepair :: "'p \<Rightarrow> bool"
    and participant :: "'p"
  assumes "causalConsent participant"
    "\<forall> p. causalConsent p \<longrightarrow> morallyResponsible p"
    "\<forall> p. morallyResponsible p \<longrightarrow> causalConsent p \<longrightarrow> owesRepair p"
  shows "owesRepair participant"
  using assms by blast

lemma responsibility_for_causing_a_wrong_can_extend_beyond_the_person_who_performed_the_outward_act:
  fixes performs contributes responsible :: "'p \<Rightarrow> bool"
    and otherPerson :: "'p"
  assumes "contributes otherPerson \<and> \<not> performs otherPerson"
    "\<forall> p. contributes p \<longrightarrow> responsible p"
  shows "responsible otherPerson \<and> \<not> performs otherPerson"
  using assms by blast

lemma several_grounds_of_responsibility_do_not_multiply_a_creditors_right_to_one_full_repair:
  fixes owed held :: nat
  assumes "held \<le> owed"
  shows "owed - (held + (owed - held)) = 0"
  using assms by (rule one_full_repair_leaves_no_further_shortfall_at_the_original_creditor)

lemma omission_can_be_attributed_on_an_official_ground_only_where_the_office_supplied_a_duty_to_act:
  fixes omitted chargedByOffice liableOnOfficialGround :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "omitted person"
    "\<not> chargedByOffice person"
    "\<forall> p. liableOnOfficialGround p \<longrightarrow> chargedByOffice p"
  shows "omitted person \<and> \<not> liableOnOfficialGround person"
  using assms by blast

lemma the_general_timing_of_affirmative_precepts_would_allow_delay_only_if_no_negative_precept_also_applied:
  fixes affirmative fixesEveryTime :: "'r \<Rightarrow> bool"
    and precept :: "'r"
  assumes "affirmative precept"
    "\<forall> r. affirmative r \<longrightarrow> \<not> fixesEveryTime r"
  shows "\<not> fixesEveryTime precept"
  using assms by blast

lemma inability_to_pay_immediately_refutes_an_unrestricted_claim_of_immediate_physical_performance:
  fixes canPayNow owesImmediatePerformance :: "'p \<Rightarrow> bool"
    and debtor :: "'p"
  assumes "\<not> canPayNow debtor"
    "\<forall> p. owesImmediatePerformance p \<longrightarrow> canPayNow p"
  shows "\<not> (\<forall> p. owesImmediatePerformance p)"
  using assms by blast

lemma treating_time_in_restitution_as_wholly_undetermined_extends_a_rule_about_prudential_circumstances_to_every_case:
  fixes circumstance hasFixedRequirement :: "'c \<Rightarrow> bool"
    and timing :: "'c"
  assumes "circumstance timing"
    "\<forall> c. circumstance c \<longrightarrow> \<not> hasFixedRequirement c"
  shows "\<not> hasFixedRequirement timing"
  using assms by blast

lemma leviticuss_rule_against_withholding_earned_wages_provides_a_case_in_which_a_debt_may_not_be_delayed:
  fixes earnedWages due mayDelay :: "'d \<Rightarrow> bool"
    and wages :: "'d"
  assumes "earnedWages wages"
    "due wages"
    "\<forall> d. earnedWages d \<longrightarrow> due d \<longrightarrow> \<not> mayDelay d"
  shows "\<exists> d. due d \<and> \<not> mayDelay d"
  using assms by blast

lemma the_affirmative_form_of_restitution_includes_a_negative_obligation_against_unjust_retention:
  fixes returnDue returned authorizedDelay justifiedRetention :: "'g \<Rightarrow> bool"
    and thing :: "'g"
  assumes "returnDue thing"
    "\<not> returned thing"
    "\<not> authorizedDelay thing"
    "\<forall> g. returnDue g \<longrightarrow> justifiedRetention g \<longrightarrow> returned g \<or> authorizedDelay g"
  shows "\<not> justifiedRetention thing"
  using assms by (rule delay_without_the_owners_consent_can_continue_a_deprivation)

lemma inability_to_make_immediate_payment_can_coexist_with_an_obligation_to_seek_an_extension:
  fixes canPayNow owesImmediatePayment shouldSeekExtension :: "'p \<Rightarrow> bool"
    and debtor :: "'p"
  assumes "\<not> canPayNow debtor"
    "\<forall> p. owesImmediatePayment p \<longrightarrow> canPayNow p"
    "shouldSeekExtension debtor"
  shows "\<not> owesImmediatePayment debtor \<and> shouldSeekExtension debtor"
  using assms by blast

lemma timing_becomes_determinate_when_delay_itself_constitutes_a_continuing_injustice:
  fixes delay wrongfulRetention permissible :: "'a \<Rightarrow> bool"
    and postponement :: "'a"
  assumes "delay postponement"
    "\<forall> a. delay a \<longrightarrow> wrongfulRetention a"
    "\<forall> a. permissible a \<longrightarrow> \<not> wrongfulRetention a"
  shows "\<not> permissible postponement"
  using assms by blast

end
