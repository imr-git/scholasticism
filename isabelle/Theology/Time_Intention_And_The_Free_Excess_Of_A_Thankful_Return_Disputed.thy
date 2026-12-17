theory Time_Intention_And_The_Free_Excess_Of_A_Thankful_Return_Disputed
  imports Particular_Benefactors_Two_Measures_Of_Gift_And_The_Recipients_Will_Disputed
begin

lemma the_rule_for_an_undated_debt_reaches_a_gift_only_if_it_applies_to_debts_of_gratitude:
  fixes lacksDeadline immediatelyDue :: "'d \<Rightarrow> bool"
    and debtOfGratitude :: "'d"
  assumes "lacksDeadline debtOfGratitude"
    "\<forall> d. lacksDeadline d \<longrightarrow> immediatelyDue d"
  shows "immediatelyDue debtOfGratitude"
  using assms by blast

lemma greater_fervor_recommends_immediate_action_only_if_immediacy_is_a_sign_of_well_ordered_fervor:
  fixes swift fervent praiseworthy :: "'a \<Rightarrow> bool"
    and repayment :: "'a"
  assumes "swift repayment"
    "\<forall> a. swift a \<longrightarrow> fervent a"
    "\<forall> a. fervent a \<longrightarrow> praiseworthy a"
  shows "praiseworthy repayment"
  using assms by blast

lemma matching_the_givers_promptness_implies_the_same_time_of_return_only_if_suitable_times_coincide:
  fixes fittingToGive fittingToReturn :: "'t \<Rightarrow> bool"
    and now :: "'t"
  assumes "fittingToGive now"
    "\<not> fittingToReturn now"
  shows "\<not> (\<forall> t. fittingToGive t \<longrightarrow> fittingToReturn t)"
  using assms by blast

lemma senecas_hasty_debtor_supplies_a_case_where_speed_alone_is_no_sign_of_gratitude:
  fixes quick expressesGratitude :: "'a \<Rightarrow> bool"
    and hurriedSettlement :: "'a"
  assumes "quick hurriedSettlement"
    "\<not> expressesGratitude hurriedSettlement"
  shows "\<not> (\<forall> a. quick a \<longrightarrow> expressesGratitude a)"
  using assms by blast

lemma an_obligation_to_acknowledge_a_gift_now_and_to_wait_for_a_fitting_material_return_are_compatible:
  fixes owesAcknowledgment suitableForReturn owesImmediateGift :: "'t \<Rightarrow> bool"
    and now :: "'t"
  assumes "owesAcknowledgment now"
    "\<not> suitableForReturn now"
    "\<forall> t. owesImmediateGift t \<longrightarrow> suitableForReturn t"
  shows "owesAcknowledgment now \<and> \<not> owesImmediateGift now"
  by (rule prompt_gratitude_of_will_can_precede_a_suitable_material_return[where suitableForReturn=suitableForReturn]) (use assms in auto)+

lemma enthusiasm_that_anticipates_the_fitting_time_can_fail_the_condition_of_reasonable_fervor:
  fixes fervent fittingTime praiseworthy :: "'a \<Rightarrow> bool"
    and premature :: "'a"
  assumes "fervent premature"
    "\<not> fittingTime premature"
    "\<forall> a. praiseworthy a \<longrightarrow> fittingTime a"
  shows "fervent premature \<and> \<not> praiseworthy premature"
  using assms by blast

lemma the_shared_norm_of_promptness_for_giving_and_returning_begins_at_each_acts_appropriate_time:
  fixes fittingAt noFurtherDelay :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and gift returnGift :: "'a"
    and first later :: "'t"
  assumes "fittingAt gift first"
    "fittingAt returnGift later"
    "\<forall> a t. fittingAt a t \<longrightarrow> noFurtherDelay a t"
  shows "noFurtherDelay gift first \<and> noFurtherDelay returnGift later"
  using assms by blast

lemma the_etymological_appeal_to_a_benefit_as_a_deed_needs_an_exhaustive_account_of_what_is_morally_assessed:
  fixes effect :: "'g \<Rightarrow> 'm"
    and intention :: "'g \<Rightarrow> 'i"
    and first second :: "'g"
  assumes "effect first = effect second"
    "intention first \<noteq> intention second"
  shows "\<not> (\<forall> a b. effect a = effect b \<longrightarrow> intention a = intention b)"
  by (rule equal_transfers_can_differ_in_generosity_of_intention[where first=first and second=second]) (use assms in auto)+

lemma the_equality_rule_of_justice_reaches_gratitude_only_if_its_annexed_parts_inherit_the_same_measure:
  fixes annexedToJustice measuresExternalEquality :: "'v \<Rightarrow> bool"
    and gratitude :: "'v"
  assumes "annexedToJustice gratitude"
    "\<forall> v. annexedToJustice v \<longrightarrow> measuresExternalEquality v"
  shows "measuresExternalEquality gratitude"
  using assms by blast

lemma absence_of_direct_access_to_the_givers_heart_does_not_yet_exclude_every_inference_about_intention:
  fixes knowsDirectly canInferFromSigns :: "'p \<Rightarrow> bool"
    and observer :: "'p"
  assumes "\<not> knowsDirectly observer"
    "canInferFromSigns observer"
  shows "\<not> (\<forall> p. canInferFromSigns p \<longrightarrow> knowsDirectly p)"
  using assms by blast

lemma senecas_small_gift_freely_given_tests_a_measure_based_only_on_the_external_amount:
  fixes largerMaterial greaterDebt :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and small great :: "'g"
  assumes "largerMaterial great small"
    "greaterDebt small great"
    "\<forall> a b. greaterDebt a b \<longrightarrow> \<not> greaterDebt b a"
  shows "\<not> (\<forall> a b. largerMaterial a b \<longrightarrow> greaterDebt a b)"
  using assms by blast

lemma a_benefits_external_effect_and_the_will_that_specifies_it_as_generous_are_two_aspects_of_one_gift:
  fixes producesAdvantage generousWill praiseworthyGift :: "'a \<Rightarrow> bool"
    and unintendedBenefit :: "'a"
  assumes "producesAdvantage unintendedBenefit"
    "\<not> generousWill unintendedBenefit"
    "\<forall> a. praiseworthyGift a \<longrightarrow> generousWill a"
  shows "producesAdvantage unintendedBenefit \<and> \<not> praiseworthyGift unintendedBenefit"
  using assms by blast

lemma classification_by_reduction_to_justice_does_not_make_gratitude_a_species_of_strict_exchange:
  fixes moralDebt legalDebt :: "'d \<Rightarrow> bool"
    and gift :: "'d"
  assumes "moralDebt gift"
    "\<not> legalDebt gift"
  shows "\<not> (\<forall> d. moralDebt d \<longrightarrow> legalDebt d)"
  using assms by blast

lemma prompt_and_joyful_giving_can_be_observed_as_a_sign_without_direct_knowledge_of_the_heart:
  fixes givenJoyfully signOfGoodwill directInsight :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "givenJoyfully gift"
    "\<forall> a. givenJoyfully a \<longrightarrow> signOfGoodwill a"
    "\<not> directInsight gift"
  shows "signOfGoodwill gift \<and> \<not> directInsight gift"
  using assms by blast

lemma the_parental_example_defeats_an_unqualified_demand_for_a_materially_larger_return:
  fixes feasibleLarge feasibleEqual :: "'g \<Rightarrow> bool"
    and parentalGift :: "'g"
  assumes "\<not> feasibleEqual parentalGift"
    "\<forall> g. feasibleLarge g \<longrightarrow> feasibleEqual g"
  shows "\<not> feasibleLarge parentalGift"
  using assms by blast

lemma every_positive_surplus_can_be_the_beginning_of_a_further_return_without_a_largest_finite_payment:
  "\<not> (\<exists>largest :: nat. \<forall>candidate :: nat. candidate \<le> largest)"
proof
  assume "\<exists>largest :: nat. \<forall>candidate :: nat. candidate \<le> largest"
  then obtain largest :: nat where upper: "\<forall>candidate :: nat. candidate \<le> largest" by blast
  from upper have "Suc largest \<le> largest" by blast
  then show False by simp
qed

lemma an_excess_of_material_amount_violates_gratitude_only_if_equality_of_external_things_is_its_measure:
  fixes excessAmount violatesDueMeasure :: "'a \<Rightarrow> bool"
    and returnGift :: "'a"
  assumes "excessAmount returnGift"
    "\<forall> a. excessAmount a \<longrightarrow> violatesDueMeasure a"
  shows "violatesDueMeasure returnGift"
  using assms by blast

lemma aristotles_initiative_after_repayment_corresponds_to_a_positive_free_surplus_in_the_quantitative_example:
  fixes gift returned :: nat
  assumes "gift < returned"
  shows "\<exists>surplus :: nat. 0 < surplus \<and> returned = gift + surplus"
  using a_return_beyond_equivalence_contains_a_positive_free_excess[where gift=gift and returned=returned] assms by (rule iffD1)

lemma the_inability_to_return_the_gift_of_life_in_kind_need_not_exclude_a_grateful_will:
  fixes canEqualMaterialReturn willingToReturn :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "\<not> canEqualMaterialReturn child"
    "willingToReturn child"
  shows "\<not> (\<forall> p. willingToReturn p \<longrightarrow> canEqualMaterialReturn p)"
  using assms by blast

lemma an_ongoing_obligation_from_charity_is_compatible_with_a_finite_act_of_repayment:
  fixes returnMade debtOfLoveContinues :: "'t \<Rightarrow> bool"
    and occasion :: "'t"
  assumes "returnMade occasion"
    "debtOfLoveContinues occasion"
  shows "\<not> (\<forall> t. returnMade t \<longrightarrow> \<not> debtOfLoveContinues t)"
  using assms by blast

lemma a_material_surplus_can_express_equality_of_generous_readiness_between_giver_and_recipient:
  fixes amount :: "'g \<Rightarrow> 'm"
    and willingDisposition :: "'g \<Rightarrow> 'i"
    and gift returnGift :: "'g"
  assumes "amount gift \<noteq> amount returnGift"
    "willingDisposition gift = willingDisposition returnGift"
  shows "\<not> (\<forall> a b. willingDisposition a = willingDisposition b \<longrightarrow> amount a = amount b)"
  using assms by blast

end
