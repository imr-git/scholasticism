theory The_Two_Directions_And_Measures_Of_Particular_Justice_Disputed
  imports Written_Law_Equity_And_Public_Jurisdiction_Disputed Justice_And_Proportion
begin

lemma an_exhaustive_distribution_that_harmed_the_community_would_fail_the_common_good_condition_assumed_in_the_objection:
  fixes exhaustsStock harmsCommunity just :: "'a \<Rightarrow> bool"
    and allotment :: "'a"
  assumes "exhaustsStock allotment"
    "\<forall> a. exhaustsStock a \<longrightarrow> harmsCommunity a"
    "\<forall> a. just a \<longrightarrow> \<not> harmsCommunity a"
  shows "\<not> just allotment"
  using assms by blast

lemma the_objection_to_distribution_as_rendering_a_due_identifies_all_entitlement_with_prior_private_title:
  fixes priorPrivateTitle rendersDue :: "'a \<Rightarrow> bool"
    and allotment :: "'a"
  assumes "\<not> priorPrivateTitle allotment"
    "\<forall> a. rendersDue a \<longrightarrow> priorPrivateTitle a"
  shows "\<not> rendersDue allotment"
  using assms by blast

lemma requiring_each_possessor_of_distributive_justice_to_hold_the_distributing_office_would_exclude_subjects_from_the_virtue:
  fixes possessesVirtue distributes presides :: "'p \<Rightarrow> bool"
    and subjectPerson :: "'p"
  assumes "\<forall> p. possessesVirtue p \<longrightarrow> distributes p"
    "\<forall> p. distributes p \<longrightarrow> presides p"
    "\<not> presides subjectPerson"
  shows "\<not> possessesVirtue subjectPerson"
  using assms by blast

lemma assigning_every_use_of_common_goods_to_legal_justice_would_absorb_the_distributive_act_under_that_rule:
  fixes distributesFromCommon concernsCommon legalJustice :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "distributesFromCommon deed"
    "\<forall> a. distributesFromCommon a \<longrightarrow> concernsCommon a"
    "\<forall> a. concernsCommon a \<longrightarrow> legalJustice a"
  shows "legalJustice deed"
  using assms by blast

lemma identifying_the_number_of_recipients_as_the_only_difference_would_leave_the_two_species_undistinguished:
  fixes formOfDebt :: "'a \<Rightarrow> 'r"
    and distribution exchange :: "'a"
  assumes "formOfDebt distribution = formOfDebt exchange"
  shows "\<not> (formOfDebt distribution \<noteq> formOfDebt exchange)"
  using assms by blast

lemma aristotles_two_directive_offices_differ_by_whether_their_source_is_the_common_stock_or_a_private_holding:
  fixes origin :: "'r \<Rightarrow> 'g"
    and distribution exchange :: "'r"
    and commonStock privateHolding :: "'g"
  assumes "origin distribution = commonStock"
    "origin exchange = privateHolding"
    "commonStock \<noteq> privateHolding"
  shows "distribution \<noteq> exchange"
  using assms by (rule distribution_and_exchange_have_different_directions_between_part_and_whole)

lemma a_moderate_distribution_can_preserve_a_required_reserve_of_common_goods:
  fixes stock reserve distributed :: nat
  assumes "reserve \<le> stock" "distributed \<le> stock - reserve"
  shows "reserve \<le> stock - distributed" using assms by arith

lemma a_members_claim_on_the_common_stock_can_precede_private_title_to_the_particular_goods_allotted:
  fixes member :: "'p \<Rightarrow> bool"
    and shareDue privateTitle :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and participant :: "'p"
    and goods :: "'g"
  assumes "member participant"
    "\<forall> p. member p \<longrightarrow> shareDue p goods"
    "\<not> privateTitle participant goods"
  shows "shareDue participant goods \<and> \<not> privateTitle participant goods"
  using assms by blast

lemma acceptance_of_a_just_share_can_belong_to_someone_who_lacks_the_public_office_of_distributing:
  fixes acceptsFairShare distributesPublicly holdsOffice :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "acceptsFairShare recipient"
    "\<not> holdsOffice recipient"
    "\<forall> p. distributesPublicly p \<longrightarrow> holdsOffice p"
  shows "acceptsFairShare recipient \<and> \<not> distributesPublicly recipient"
  using assms by blast

lemma reversing_the_order_between_a_person_and_the_common_good_changes_the_endpoint_of_the_direction:
  fixes endOf :: "'a \<Rightarrow> 'g"
    and legalAct distributiveAct :: "'a"
    and commonGood personalShare :: "'g"
  assumes "endOf legalAct = commonGood"
    "endOf distributiveAct = personalShare"
    "commonGood \<noteq> personalShare"
  shows "legalAct \<noteq> distributiveAct"
  using assms by metis

lemma the_number_of_recipients_cannot_by_itself_determine_the_ground_on_which_a_share_or_repayment_is_due:
  fixes recipients :: "'a \<Rightarrow> nat"
    and groundOfDebt :: "'a \<Rightarrow> 'd"
    and share repayment :: "'a"
  assumes "recipients share = recipients repayment"
    "groundOfDebt share \<noteq> groundOfDebt repayment"
  shows "\<not> (\<forall> a b. recipients a = recipients b \<longrightarrow> groundOfDebt a = groundOfDebt b)"
  using assms by blast

lemma a_common_genus_would_force_one_measure_only_if_all_its_species_had_to_fix_the_mean_in_the_same_way:
  fixes genusOf :: "'v \<Rightarrow> 'g"
    and measureOf :: "'v \<Rightarrow> 'm"
    and distribution exchange :: "'v"
  assumes "genusOf distribution = genusOf exchange"
    "\<forall> v w. genusOf v = genusOf w \<longrightarrow> measureOf v = measureOf w"
  shows "measureOf distribution = measureOf exchange"
  using assms by blast

lemma identifying_the_form_of_a_virtue_with_one_formula_for_its_mean_would_rule_out_diverse_formulas_within_justice:
  fixes formOf :: "'v \<Rightarrow> 'f"
    and measureOf :: "'v \<Rightarrow> 'm"
    and distribution exchange :: "'v"
  assumes "formOf distribution = formOf exchange"
    "\<forall> v w. formOf v = formOf w \<longrightarrow> measureOf v = measureOf w"
  shows "measureOf distribution = measureOf exchange"
  using assms by blast

lemma an_objective_measure_that_varies_with_a_personal_relation_is_compatible_with_an_equalizing_rule_in_the_case:
  fixes relation :: "'i \<Rightarrow> 'r"
    and redress :: "'r \<Rightarrow> 'd"
    and first second :: "'i"
  assumes "relation first \<noteq> relation second"
    "\<forall> r s. redress r = redress s \<longrightarrow> r = s"
  shows "redress (relation first) \<noteq> redress (relation second)"
  using assms by (rule applying_one_rule_to_different_objective_relations_can_yield_different_measures_of_redress)

lemma the_six_to_four_and_three_to_two_ratios_agree_despite_different_arithmetic_differences:
  "proportionate_shares 3 2 6 4 \<and> (6::nat) - 4 \<noteq> 3 - 2"
  by (simp add: proportionate_shares_def)

lemma an_external_mean_can_vary_with_the_kind_of_relation_despite_the_universal_requirement_of_reasoned_measure:
  fixes accordsWithReason :: "'a \<Rightarrow> bool"
    and exteriorMeasure :: "'a \<Rightarrow> 'm"
    and allotment repayment :: "'a"
  assumes "accordsWithReason allotment \<and> accordsWithReason repayment"
    "exteriorMeasure allotment \<noteq> exteriorMeasure repayment"
  shows "accordsWithReason allotment \<and> accordsWithReason repayment \<and> allotment \<noteq> repayment"
  using assms by metis

lemma multiplying_both_distributive_shares_by_the_same_factor_preserves_the_shape_of_their_equality:
  fixes weightA weightB scale :: nat
  shows "proportionate_shares weightA weightB (scale * weightA) (scale * weightB)"
  by (simp add: proportionate_shares_def algebra_simps)

lemma a_personal_condition_can_change_the_amount_of_a_claim_while_the_rule_of_equal_recompense_stays_fixed:
  fixes amountDue paid :: "'c \<Rightarrow> nat"
    and first second :: "'c"
  assumes "amountDue first \<noteq> amountDue second"
    "paid first = amountDue first"
    "paid second = amountDue second"
  shows "paid first \<noteq> paid second"
  using assms by metis

end
