theory Sustaining_The_Ministry_And_Specifying_A_Rate_Disputed
  imports Prior_Claims_And_The_Measures_Of_First_Fruits_Disputed Tithes_And_Support
begin

lemma the_objection_from_leviticus_needs_the_source_of_an_exact_proportion_to_exhaust_the_sources_of_obligation:
  fixes onlyOldJudicialOrCeremonial bindingUnderNewRule :: "'r \<Rightarrow> bool"
    and rate :: "'r"
  assumes "onlyOldJudicialOrCeremonial rate"
    "\<forall> r. onlyOldJudicialOrCeremonial r \<longrightarrow> \<not> bindingUnderNewRule r"
  shows "\<not> bindingUnderNewRule rate"
  using assms by blast

lemma the_objection_from_apostolic_teaching_excludes_the_exact_tenth_only_under_a_requirement_of_express_promulgation:
  fixes apostolicallySpecified bindingRate :: "'r \<Rightarrow> bool"
    and tenth :: "'r"
  assumes "\<not> apostolicallySpecified tenth"
    "\<forall> r. bindingRate r \<longrightarrow> apostolicallySpecified r"
  shows "\<not> bindingRate tenth"
  using assms by blast

lemma jacobs_vow_supplies_an_example_of_a_personal_promise_before_the_written_law:
  fixes promisedByJacob dueFromPromise generalWrittenPrecept :: "'a \<Rightarrow> bool"
    and tenth :: "'a"
  assumes "promisedByJacob tenth"
    "\<forall> a. promisedByJacob a \<longrightarrow> dueFromPromise a"
    "\<not> generalWrittenPrecept tenth"
  shows "dueFromPromise tenth \<and> \<not> generalWrittenPrecept tenth"
  using assms by blast

lemma the_objection_from_three_tithes_requires_a_uniform_rule_of_cessation_across_different_uses:
  fixes currentlyBinding :: "'r \<Rightarrow> bool"
    and levitical festival :: "'r"
  assumes "\<not> currentlyBinding festival"
    "currentlyBinding levitical \<longrightarrow> currentlyBinding festival"
  shows "\<not> currentlyBinding levitical"
  using assms by blast

lemma the_objection_from_nonpayment_presumes_that_undemanded_payment_is_due_immediately_in_every_locality:
  fixes atOnceDue unpaid culpablyRefuses :: "'p \<Rightarrow> bool"
    and resident :: "'p"
  assumes "atOnceDue resident"
    "unpaid resident"
    "\<forall> p. atOnceDue p \<longrightarrow> unpaid p \<longrightarrow> culpablyRefuses p"
  shows "culpablyRefuses resident"
  using assms by blast

lemma the_authority_ascribed_to_augustine_treats_a_tithe_already_due_as_anothers_claim:
  fixes dueTithe anotherHasClaim :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "dueTithe good"
    "\<forall> g. dueTithe g \<longrightarrow> anotherHasClaim g"
  shows "anotherHasClaim good"
  using assms by blast

lemma the_respondeos_two_sufficient_rates_supply_the_first_objections_cross_referenced_answer:
  "\<exists>r s :: nat. r \<noteq> s \<and> 10 \<le> 100 div r \<and> 10 \<le> 100 div s"
  by (rule two_rates_can_meet_one_maintenance_requirement)

lemma the_matthean_wage_and_pauline_support_principles_supply_entitlement_before_any_exact_rate_is_fixed:
  fixes ministers owedSupport exactFractionSpecifiedByGospel :: "'p \<Rightarrow> bool"
    and worker :: "'p"
  assumes "ministers worker"
    "\<forall> p. ministers p \<longrightarrow> owedSupport p"
    "\<not> exactFractionSpecifiedByGospel worker"
  shows "owedSupport worker \<and> \<not> exactFractionSpecifiedByGospel worker"
  using assms by blast

lemma abrahams_gift_to_melchizedek_and_jacobs_vow_do_not_name_the_same_immediate_recipient:
  fixes immediateDestination :: "'g \<Rightarrow> 'p"
    and abrahamsGift jacobsGift :: "'g"
    and melchizedek divineWorship :: "'p"
  assumes "immediateDestination abrahamsGift = melchizedek"
    "immediateDestination jacobsGift = divineWorship"
    "melchizedek \<noteq> divineWorship"
  shows "immediateDestination abrahamsGift \<noteq> immediateDestination jacobsGift"
  using assms by metis

lemma a_festive_observance_and_a_provision_for_the_poor_can_have_different_successors_in_aquinass_account:
  fixes calledTithe continuesAsDuty :: "'r \<Rightarrow> bool"
    and festive charitable :: "'r"
  assumes "calledTithe festive"
    "calledTithe charitable"
    "\<not> continuesAsDuty festive"
    "continuesAsDuty charitable"
  shows "\<exists> a b. calledTithe a \<and> calledTithe b \<and> \<not> continuesAsDuty a \<and> continuesAsDuty b"
  using assms by blast

lemma declining_to_press_a_claim_can_be_consistent_with_holding_that_claim:
  fixes holdsSupportRight exercisesRightNow :: "'p \<Rightarrow> bool"
    and paul :: "'p"
  assumes "holdsSupportRight paul"
    "\<not> exercisesRightNow paul"
  shows "\<not> (\<forall> p. holdsSupportRight p \<longrightarrow> exercisesRightNow p)"
  using assms by blast

lemma the_objection_about_income_from_work_treats_the_scope_of_the_old_agricultural_precept_as_exhaustive:
  fixes oldSpecified newerLiability :: "'g \<Rightarrow> bool"
    and earnings :: "'g"
  assumes "\<not> oldSpecified earnings"
    "\<forall> g. newerLiability g \<longrightarrow> oldSpecified g"
  shows "\<not> newerLiability earnings"
  using assms by blast

lemma the_objection_from_wrongful_gains_extends_a_rule_of_offerings_to_the_whole_field_of_tithes:
  fixes eligibleForOffering liableForTithe :: "'g \<Rightarrow> bool"
    and wrongfulGain :: "'g"
  assumes "\<not> eligibleForOffering wrongfulGain"
    "\<forall> g. liableForTithe g \<longrightarrow> eligibleForOffering g"
  shows "\<not> liableForTithe wrongfulGain"
  using assms by blast

lemma the_enumerated_goods_in_leviticus_exclude_garden_herbs_only_if_the_list_is_exhaustive:
  fixes explicitlyListed underFixedPrecept :: "'g \<Rightarrow> bool"
    and herb :: "'g"
  assumes "\<not> explicitlyListed herb"
    "\<forall> g. underFixedPrecept g \<longrightarrow> explicitlyListed g"
  shows "\<not> underFixedPrecept herb"
  using assms by blast

lemma a_loss_before_payment_distinguishes_goods_ever_received_from_goods_currently_at_ones_disposal:
  fixes onceReceived presentlyDisposable :: "'g \<Rightarrow> bool"
    and lostGood :: "'g"
  assumes "onceReceived lostGood"
    "\<not> presentlyDisposable lostGood"
  shows "\<not> (\<forall> g. onceReceived g \<longrightarrow> presentlyDisposable g)"
  using assms by blast

lemma the_scope_of_jacobs_vow_extends_to_each_good_within_the_class_of_divine_gifts:
  fixes possessed divineGift withinVow :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. possessed g \<longrightarrow> divineGift g"
    "\<forall> g. divineGift g \<longrightarrow> withinVow g"
  shows "\<forall> g. possessed g \<longrightarrow> withinVow g"
  using assms by blast

lemma landless_earners_would_make_no_contribution_under_a_rule_that_reached_only_agricultural_yield:
  fixes hasLandIncome earnsByTrade contributesByLandRule :: "'p \<Rightarrow> bool"
    and artisan :: "'p"
  assumes "earnsByTrade artisan"
    "\<not> hasLandIncome artisan"
    "\<forall> p. contributesByLandRule p \<longrightarrow> hasLandIncome p"
  shows "earnsByTrade artisan \<and> \<not> contributesByLandRule artisan"
  using assms by blast

lemma goods_that_remain_anothers_by_injustice_have_a_claim_of_restitution_before_they_can_be_counted_as_ones_own:
  fixes owedBack retainedAsOwn inOwnTitheBase :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "owedBack good"
    "\<forall> g. owedBack g \<longrightarrow> \<not> retainedAsOwn g"
    "\<forall> g. inOwnTitheBase g \<longrightarrow> retainedAsOwn g"
  shows "\<not> inOwnTitheBase good"
  using assms by blast

lemma matthews_rebuke_can_target_neglect_of_weightier_precepts_while_leaving_a_minor_gift_commendable:
  fixes commendable censuredForNeglect :: "'a \<Rightarrow> bool"
    and smallGift neglect :: "'a"
  assumes "commendable smallGift"
    "censuredForNeglect neglect"
    "smallGift \<noteq> neglect"
  shows "\<exists> a b. commendable a \<and> censuredForNeglect b \<and> a \<noteq> b"
  using assms by blast

lemma a_single_debt_payable_by_either_party_is_discharged_once_either_has_paid:
  fixes owesThisBalance :: "'p \<Rightarrow> bool"
    and balanceOpen :: "bool"
    and buyer seller :: "'p"
  assumes "\<forall> p. owesThisBalance p \<longrightarrow> balanceOpen"
    "\<not> balanceOpen"
  shows "\<not> owesThisBalance buyer \<and> \<not> owesThisBalance seller"
  using assms by blast

end
