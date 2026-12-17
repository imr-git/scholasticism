theory Aquinas_SupplementCommonAndSpecialPrayers
  imports Aquinas_SupplementBurialAndAllocation
begin

lemma another_listener_does_not_diminish_a_hearers_understanding_merely_by_hearing_the_same_lecture:
  fixes one other lecture :: "'e"
    and hears understands :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "hears one lecture \<and> hears other lecture"
      "understands one lecture"
  shows "(\<exists> instruction. hears one instruction \<and> hears other instruction \<and> understands one instruction)"
  using assms by blast

lemma distinct_petitions_for_additional_persons_need_not_redirect_the_original_sacrificial_intention:
  fixes mainAct addedPrayer named other :: "'e"
    and directed :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "directed mainAct named \<and> \<not> directed mainAct other"
      "directed addedPrayer other"
  shows "((\<exists> p. directed p other)) \<and> \<not> directed mainAct other"
  using assms by blast

lemma equal_ease_for_the_divine_agent_does_not_entail_equal_allocation_of_a_finite_human_satisfaction:
  fixes single several :: "'e"
    and divineCapacity allottedShare :: "'e \<Rightarrow> nat"
  assumes "divineCapacity single = divineCapacity several"
      "allottedShare single \<noteq> allottedShare several"
  shows "\<not> ((\<forall> x y. divineCapacity x = divineCapacity y \<longrightarrow> allottedShare x = allottedShare y))"
  using assms by blast

lemma the_apparent_pointlessness_of_a_special_mass_follows_only_if_the_shared_work_preserves_every_individual_effect:
  fixes special common :: "'e"
    and equalForEveryRecipient :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and providesDistinctBenefit :: "'e \<Rightarrow> bool"
  assumes "equalForEveryRecipient special common"
      "equalForEveryRecipient special common \<longrightarrow> \<not> providesDistinctBenefit special"
  shows "\<not> providesDistinctBenefit special"
  using assms by blast

lemma under_a_fixed_budget_a_positive_allocation_to_one_recipient_leaves_less_than_the_whole_for_another:
  fixes whole first second :: "nat"
  assumes "first + second \<le> whole"
      "0 < second"
  shows "first < whole"
  using assms by arith

lemma with_a_positive_second_share_the_first_recipient_gets_less_payment_while_shared_consolation_can_remain_undiminished:
  fixes total firstCredit secondCredit :: "nat"
    and firstConsoled secondConsoled :: "bool"
  assumes "firstCredit + secondCredit \<le> total"
      "0 < secondCredit"
      "firstConsoled \<and> secondConsoled"
  shows "firstCredit < total \<and> firstConsoled \<and> secondConsoled"
  using assms by arith

lemma receptivity_to_teaching_and_assignment_of_a_debt_can_vary_independently:
  fixes one other :: "'e"
    and abilityToLearn assignedPayment :: "'e \<Rightarrow> nat"
  assumes "abilityToLearn one = abilityToLearn other"
      "assignedPayment one \<noteq> assignedPayment other"
  shows "\<not> ((\<forall> x y. abilityToLearn x = abilityToLearn y \<longrightarrow> assignedPayment x = assignedPayment y))"
  using assms by blast

lemma a_distinct_prayer_for_others_can_keep_the_initial_payment_wholly_assigned_to_its_named_recipient:
  fixes payment named other :: "nat"
    and prayedForOther :: "bool"
  assumes "named \<noteq> other"
      "prayedForOther"
  shows "payment_by_designation payment named named = payment \<and> payment_by_designation payment named other = 0 \<and> prayedForOther"
  using assms by (simp add: payment_by_designation_def)

lemma unlimited_power_to_grant_still_allows_the_satisfactory_amount_of_the_petitioners_act_to_be_finite:
  fixes capacity sharedCredit personalCredit :: "nat"
  assumes "personalCredit \<le> capacity"
      "sharedCredit < personalCredit"
  shows "sharedCredit < capacity \<and> sharedCredit \<noteq> personalCredit"
  using assms by arith

lemma equal_conditional_eligibility_does_not_require_equal_receipt_when_personally_directed_additional_help_differs:
  fixes one other :: "'e"
    and eligibility additionalHelp :: "'e \<Rightarrow> nat"
  assumes "eligibility one = eligibility other"
      "additionalHelp one \<noteq> additionalHelp other"
  shows "\<not> ((\<forall> x y. eligibility x = eligibility y \<longrightarrow> additionalHelp x = additionalHelp y))"
  using assms by blast

lemma the_eucharists_reference_to_christs_infinite_power_does_not_establish_complete_release_for_every_particular_application:
  fixes offering :: "'e"
    and signifiesInfinitePower paysEveryDebt :: "'e \<Rightarrow> bool"
  assumes "signifiesInfinitePower offering \<and> \<not> paysEveryDebt offering"
  shows "\<not> ((\<forall> x. signifiesInfinitePower x \<longrightarrow> paysEveryDebt x))"
  using assms by blast

lemma a_genuinely_additional_positive_good_makes_the_combined_amount_exceed_the_common_amount:
  fixes common extra :: "nat"
  assumes "0 < extra"
  shows "common < common + extra"
  using assms by arith

definition residual_at_time :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
 "residual_at_time initial_debt credit elapsed = initial_debt - (credit + elapsed)"
lemma additional_assigned_credit_can_advance_the_date_of_full_release_without_increasing_the_fullness_of_the_final_discharge:
 fixes debt common extra :: nat
 assumes "0 < extra" "common + extra \<le> debt"
 shows "debt - (common+extra) < debt-common \<and> residual_at_time debt (common+extra) (debt-(common+extra)) = 0 \<and> residual_at_time debt common (debt-common) = 0"
 using assms by (simp add: residual_at_time_def; arith)

lemma conditional_eligibility_requires_an_actual_offering_before_the_particular_benefit_follows:
  fixes person :: "'e"
    and eligible actuallyOffered receives :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. eligible p \<longrightarrow> actuallyOffered p \<longrightarrow> receives p)"
      "eligible person \<and> actuallyOffered person"
  shows "receives person"
  using assms by blast

lemma a_single_limited_credit_does_not_exhaust_a_larger_finite_debt_regardless_of_the_power_of_its_source:
  fixes debt credit :: "nat"
  assumes "credit < debt"
  shows "0 < debt - credit"
  using assms by arith

end
