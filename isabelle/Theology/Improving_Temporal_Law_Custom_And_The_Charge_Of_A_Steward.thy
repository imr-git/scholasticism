theory Improving_Temporal_Law_Custom_And_The_Charge_Of_A_Steward
  imports Public_Obligation_The_Conscience_Of_The_Ruler_And_Equitable_Judgment Changing_Conditions_Custom_And_Entrusted_Dispensation
begin

lemma money_can_provide_a_steadier_measure_of_exchange_while_its_own_value_still_changes:
  fixes moneyChange goodsChange :: "nat"
  assumes "0 < moneyChange"
    "moneyChange < goodsChange"
  shows "(moneyChange < goodsChange \<and> moneyChange \<noteq> 0) \<and> 0 < goodsChange"
  using assms by arith

lemma augustines_single_unchanging_norm_for_order_can_authorize_temporal_rules_that_assign_the_same_people_opposite_electoral_powers_at_different_times:
  fixes earlier later :: "'t"
    and trustworthy sellsVotes entitled ordered :: "'t \<Rightarrow> bool"
  assumes "trustworthy earlier"
    "sellsVotes later"
    "\<forall> t. trustworthy t \<longrightarrow> entitled t"
    "\<forall> t. sellsVotes t \<longrightarrow> \<not> entitled t"
    "ordered earlier \<and> ordered later"
  shows "(ordered earlier \<and> ordered later \<and> entitled earlier \<and> \<not> entitled later) \<and> \<not> (\<forall> s t. ordered s \<longrightarrow> ordered t \<longrightarrow> (entitled s \<longleftrightarrow> entitled t))"
proof -
 note h = augustines_contrast_between_a_temperate_electorate_and_sale_of_votes_exhibits_a_just_change_in_a_temporal_law[where earlier=earlier and later=later and trustworthy=trustworthy and sellsVotes=sellsVotes and entitled=entitled, OF assms(1-4)]
 from h assms(5) show ?thesis by blast
qed

lemma a_revised_statute_can_remove_one_known_failure_without_eliminating_every_failure_under_unchanged_public_conditions:
  fixes repaired outstanding :: "'c"
    and formerlyFails stillFails :: "'c \<Rightarrow> bool"
  assumes "formerlyFails repaired \<and> \<not> stillFails repaired"
    "stillFails outstanding"
    "\<forall> c. stillFails c \<longrightarrow> formerlyFails c"
  shows "(formerlyFails outstanding \<and> stillFails outstanding \<and> \<not> stillFails repaired) \<and> \<not> (\<forall> c. formerlyFails c \<longrightarrow> stillFails c) \<and> repaired \<noteq> outstanding"
  using assms by blast

lemma the_restoration_of_authority_to_a_few_or_even_to_one_in_augustines_example_does_not_make_the_number_of_the_new_holders_part_of_his_argument_against_the_sale_of_votes:
  fixes council sole :: "'r"
    and count :: "'r \<Rightarrow> nat"
    and chosenForCommonGood excludesSale :: "'r \<Rightarrow> bool"
  assumes "chosenForCommonGood council \<and> chosenForCommonGood sole"
    "1 < count council \<and> count sole = 1"
    "\<forall> r. chosenForCommonGood r \<longrightarrow> excludesSale r"
  shows "(excludesSale council \<and> excludesSale sole) \<and> \<not> (\<forall> r. excludesSale r \<longrightarrow> 1 < count r)"
  using assms by (metis less_irrefl)

lemma the_protection_of_inherited_custom_in_gratian_can_hold_together_with_different_legitimate_practices_in_different_churches:
  fixes churchA churchB :: "'c"
    and customA customB :: "'u"
    and usage :: "'c \<Rightarrow> 'u"
    and preserved :: "'c \<Rightarrow> bool"
  assumes "usage churchA = customA \<and> usage churchB = customB"
    "customA \<noteq> customB"
    "preserved churchA \<and> preserved churchB"
  shows "(preserved churchA \<and> preserved churchB \<and> usage churchA \<noteq> usage churchB) \<and> \<not> (\<forall> c d. preserved c \<longrightarrow> preserved d \<longrightarrow> usage c = usage d)"
  using assms by metis

lemma one_time_cost_and_recurring_benefit_can_produce_different_comparisons_at_the_date_of_reform_and_over_a_longer_interval:
  fixes unit :: "nat"
  assumes "0 < unit"
  shows "unit < 2 * unit \<and> 2 * unit < 3 * unit"
  using assms by arith

lemma a_technical_gain_that_improves_a_design_can_still_leave_a_law_change_inadmissible_because_obedience_depends_upon_habit:
  fixes legal :: "nat \<Rightarrow> nat \<Rightarrow> bool"
    and technical :: "nat \<Rightarrow> bool"
  assumes "\<forall> gain loss. legal gain loss \<longrightarrow> loss \<le> gain"
    "\<forall> gain. 0 < gain \<longrightarrow> technical gain"
  shows "\<exists> gain loss. technical gain \<and> 0 < gain \<and> \<not> legal gain loss"
proof -
 note h = a_reform_with_positive_gain_can_still_fail_a_common_good_test_that_counts_the_cost_of_breaking_custom[where admissible=legal, OF assms(1)]
 from h assms(2) show ?thesis by blast
qed

lemma the_omission_of_evident_in_one_legal_quotation_leaves_a_greater_benefit_distinct_from_a_benefit_already_established_as_evident:
  fixes proved plausible :: "'r"
    and beneficial manifest :: "'r \<Rightarrow> bool"
  assumes "beneficial proved \<and> beneficial plausible"
    "manifest proved \<and> \<not> manifest plausible"
  shows "((beneficial proved \<and> manifest proved) \<and> beneficial plausible \<and> \<not> (beneficial plausible \<and> manifest plausible)) \<and> \<not> (\<forall> r. beneficial r \<longrightarrow> manifest r)"
  using assms by blast

lemma ambroses_advice_to_monica_yields_different_saturday_practices_at_rome_and_milan_under_one_rule_of_local_observance:
  fixes rome milan :: "'c"
    and fasts localFast follows :: "'c \<Rightarrow> bool"
  assumes "localFast rome \<and> \<not> localFast milan"
    "follows rome \<and> follows milan"
    "\<forall> c. follows c \<longrightarrow> (fasts c \<longleftrightarrow> localFast c)"
  shows "(fasts rome \<and> \<not> fasts milan) \<and> \<not> (\<forall> c d. follows c \<longrightarrow> follows d \<longrightarrow> (fasts c \<longleftrightarrow> fasts d))"
  using assms by blast

lemma the_same_repeated_practice_can_interpret_a_rule_in_force_while_a_contrary_authorized_practice_can_displace_a_rule_whose_ground_has_failed:
  fixes interpreted replaced :: "'r"
    and practice clarifies groundFails repealed :: "'r \<Rightarrow> bool"
  assumes "practice interpreted \<and> practice replaced"
    "clarifies interpreted \<and> \<not> groundFails interpreted"
    "groundFails replaced"
    "\<forall> r. repealed r \<longleftrightarrow> practice r \<and> groundFails r"
  shows "(clarifies interpreted \<and> \<not> repealed interpreted \<and> repealed replaced) \<and> \<not> (\<forall> r. practice r \<longrightarrow> repealed r)"
  using assms by blast

lemma cajetans_distinction_of_the_first_unlawful_breach_from_the_later_established_custom_keeps_later_authority_from_retroactively_justifying_the_first_breach:
  fixes first late :: "'t"
    and established forbidden licit :: "'t \<Rightarrow> bool"
  assumes "forbidden first \<and> \<not> established first"
    "established late \<and> \<not> forbidden late"
    "\<forall> t. licit t \<longleftrightarrow> \<not> forbidden t"
  shows "(\<not> licit first \<and> licit late) \<and> first \<noteq> late \<and> \<not> (\<forall> s t. licit t \<longrightarrow> licit s)"
  using assms by blast

lemma isidores_rejection_of_a_corrupt_usage_does_not_condemn_a_different_custom_as_soon_as_it_too_has_been_habitually_observed:
  fixes fasting corruption :: "'u"
    and openInScripture inherited bindingUsage overrulesScripture corrupt prohibited :: "'u \<Rightarrow> bool"
  assumes "openInScripture fasting"
    "inherited fasting"
    "\<forall> u. openInScripture u \<longrightarrow> inherited u \<longrightarrow> bindingUsage u"
    "\<forall> u. openInScripture u \<longrightarrow> \<not> overrulesScripture u"
    "inherited corruption \<and> corrupt corruption"
    "\<forall> u. corrupt u \<longrightarrow> prohibited u"
    "\<forall> u. bindingUsage u \<longrightarrow> \<not> prohibited u"
  shows "(inherited corruption \<and> prohibited corruption \<and> inherited fasting \<and> \<not> prohibited fasting) \<and> \<not> (\<forall> u. inherited u \<longrightarrow> prohibited u)"
proof -
 note h = augustines_fasting_example_qualifies_customary_discipline_by_the_absence_of_a_determinate_scriptural_settlement[where fast=fasting and openInScripture=openInScripture and inherited=inherited and bindingUsage=bindingUsage and overrulesScripture=overrulesScripture, OF assms(1-4)]
 from h assms(2,5-7) show ?thesis by blast
qed

lemma deuteronomys_equal_hearing_of_great_and_small_is_consistent_with_referring_the_difficult_case_to_moses:
  fixes simple hard :: "'c"
    and heard difficult referred :: "'c \<Rightarrow> bool"
  assumes "heard simple \<and> heard hard"
    "\<not> difficult simple \<and> difficult hard"
    "\<forall> c. referred c \<longleftrightarrow> difficult c"
  shows "(heard simple \<and> heard hard \<and> \<not> referred simple \<and> referred hard) \<and> \<not> (\<forall> c d. heard c \<longrightarrow> heard d \<longrightarrow> (referred c \<longleftrightarrow> referred d))"
  using assms by blast

lemma pauls_entrusted_task_of_preaching_can_remain_binding_while_he_waives_a_right_to_support_in_carrying_it_out:
  fixes paul :: "'p"
    and entrusted mustPreach hasRight exercisesRight preachesFreely :: "'p \<Rightarrow> bool"
  assumes "entrusted paul"
    "\<forall> p. entrusted p \<longrightarrow> mustPreach p"
    "hasRight paul"
    "preachesFreely paul"
    "\<forall> p. preachesFreely p \<longrightarrow> \<not> exercisesRight p"
  shows "(mustPreach paul \<and> hasRight paul \<and> \<not> exercisesRight paul) \<and> \<not> (\<forall> p. mustPreach p \<longrightarrow> exercisesRight p)"
  using assms by blast

lemma lukes_steward_must_give_the_measured_food_at_the_due_time_so_an_appointment_is_not_alone_fulfillment_of_the_office:
  fixes diligent tardy :: "'p"
    and appointed servesPortion onTime fulfills :: "'p \<Rightarrow> bool"
  assumes "appointed diligent \<and> appointed tardy"
    "servesPortion diligent \<and> servesPortion tardy"
    "onTime diligent \<and> \<not> onTime tardy"
    "\<forall> p. fulfills p \<longleftrightarrow> appointed p \<and> servesPortion p \<and> onTime p"
  shows "(fulfills diligent \<and> \<not> fulfills tardy) \<and> \<not> (\<forall> p. appointed p \<longrightarrow> servesPortion p \<longrightarrow> fulfills p)"
  using assms by blast

lemma different_allocations_assessed_at_an_equal_rate_show_why_disparity_of_outcome_does_not_itself_prove_partiality:
  fixes rate :: "nat"
    and showsFavor :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "0 < rate"
    "\<not> showsFavor rate (2 * rate)"
  shows "(rate \<noteq> 2 * rate \<and> \<not> showsFavor rate (2 * rate)) \<and> \<not> (\<forall> a b. a \<noteq> b \<longrightarrow> showsFavor a b)"
proof -
 note h = equal_rates_can_distribute_a_common_burden_proportionately_even_when_the_two_contributions_are_unequal_in_amount[where rate=rate, OF assms(1)]
 from h assms(2) show ?thesis by blast
qed

lemma a_stewards_civil_jurisdiction_over_a_loan_exception_does_not_confer_a_commission_to_dispense_every_divine_precept:
  fixes officer :: "'p"
    and civilCharge mayPermit civilException divineCommission mayDispenseDivine :: "'p \<Rightarrow> bool"
  assumes "civilCharge officer \<and> civilException officer"
    "\<forall> p. civilCharge p \<longrightarrow> civilException p \<longrightarrow> mayPermit p"
    "\<forall> p. mayDispenseDivine p \<longrightarrow> divineCommission p"
    "\<not> divineCommission officer"
  shows "(mayPermit officer \<and> \<not> mayDispenseDivine officer) \<and> \<not> (\<forall> p. mayPermit p \<longrightarrow> mayDispenseDivine p)"
  using assms by blast

lemma the_failure_to_aim_at_the_common_good_and_the_failure_to_recognize_the_reason_for_a_dispensation_are_separable_faults:
  fixes interested mistaken :: "'p"
    and intendsCommon knowsReason faithful prudent :: "'p \<Rightarrow> bool"
  assumes "\<not> intendsCommon interested \<and> knowsReason interested"
    "intendsCommon mistaken \<and> \<not> knowsReason mistaken"
    "\<forall> p. faithful p \<longleftrightarrow> intendsCommon p"
    "\<forall> p. prudent p \<longleftrightarrow> knowsReason p"
  shows "(\<not> faithful interested \<and> prudent interested) \<and> (faithful mistaken \<and> \<not> prudent mistaken) \<and> interested \<noteq> mistaken"
  using assms by blast

end
