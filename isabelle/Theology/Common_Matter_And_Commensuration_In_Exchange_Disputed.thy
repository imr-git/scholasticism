theory Common_Matter_And_Commensuration_In_Exchange_Disputed
  imports The_Two_Directions_And_Measures_Of_Particular_Justice_Disputed
begin

lemma a_common_genus_would_require_identical_matter_if_every_difference_of_matter_divided_the_genus_itself:
  fixes genusOf :: "'v \<Rightarrow> 'g"
    and materialField :: "'v \<Rightarrow> 'm"
    and distribution exchange :: "'v"
  assumes "genusOf distribution = genusOf exchange"
    "\<forall> v w. genusOf v = genusOf w \<longrightarrow> materialField v = materialField w"
  shows "materialField distribution = materialField exchange"
  using assms by blast

lemma a_good_such_as_money_can_be_both_distributed_and_exchanged_without_identifying_the_operations:
  fixes goodIn :: "'a \<Rightarrow> 'g"
    and relation :: "'a \<Rightarrow> 'r"
    and distribution exchange :: "'a"
  assumes "goodIn distribution = goodIn exchange"
    "relation distribution \<noteq> relation exchange"
  shows "\<not> (\<forall> x y. goodIn x = goodIn y \<longrightarrow> relation x = relation y)"
  using assms by (rule the_same_external_good_can_be_distributed_or_exchanged)

lemma transactions_of_different_material_kinds_can_fall_within_one_species_of_commutative_justice:
  fixes matter :: "'a \<Rightarrow> 'm"
    and species :: "'a \<Rightarrow> 'v"
    and sale deposit :: "'a"
  assumes "matter sale \<noteq> matter deposit"
    "species sale = species deposit"
  shows "\<not> (\<forall> x y. species x = species y \<longrightarrow> matter x = matter y)"
  using assms by blast

lemma the_ethics_assigns_distinct_operations_to_distributive_and_commutative_justice:
  fixes allocatesCommonStock exchangesPrivateGoods :: "'a \<Rightarrow> bool"
    and allotment sale :: "'a"
  assumes "allocatesCommonStock allotment"
    "exchangesPrivateGoods sale \<and> \<not> allocatesCommonStock sale"
  shows "allotment \<noteq> sale \<and> exchangesPrivateGoods sale"
  using assms by metis

datatype transfer_title = FreeGift | SaleTransfer | DepositTransfer | LoanForUse
datatype kind_of_transfer_debt = NoDebt | PriceDue | ReturnAfterCustody | ReturnAfterUse
fun transfer_debt :: "transfer_title \<Rightarrow> kind_of_transfer_debt" where
  "transfer_debt FreeGift = NoDebt"
| "transfer_debt SaleTransfer = PriceDue"
| "transfer_debt DepositTransfer = ReturnAfterCustody"
| "transfer_debt LoanForUse = ReturnAfterUse"

lemma the_same_material_good_can_be_given_sold_entrusted_or_lent_with_distinct_debts:
  "transfer_debt title = NoDebt \<longleftrightarrow> title = FreeGift"
  by (cases title) simp_all

lemma the_objection_reads_matthews_measure_for_measure_formula_as_the_form_of_every_kind_of_justice:
  fixes just inScopeOfCitedFormula reciprocal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. just a \<longrightarrow> inScopeOfCitedFormula a"
    "\<forall> a. inScopeOfCitedFormula a \<longrightarrow> reciprocal a"
  shows "\<forall> a. just a \<longrightarrow> reciprocal a"
  using assms by blast

lemma treating_a_distributive_share_as_compensation_for_past_service_would_bring_it_under_reciprocity:
  fixes distributes paysForService reciprocal :: "'a \<Rightarrow> bool"
    and allotment :: "'a"
  assumes "distributes allotment"
    "\<forall> a. distributes a \<longrightarrow> paysForService a"
    "\<forall> a. paysForService a \<longrightarrow> reciprocal a"
  shows "reciprocal allotment"
  using assms by blast

lemma excluding_voluntariness_from_every_assessment_of_the_matter_would_make_the_measure_indifferent_to_that_difference:
  fixes outward :: "'a \<Rightarrow> 'g"
    and measure :: "'a \<Rightarrow> 'd"
    and intended unintended :: "'a"
  assumes "outward intended = outward unintended"
    "\<forall> x y. outward x = outward y \<longrightarrow> measure x = measure y"
  shows "measure intended = measure unintended"
  using assms by blast

lemma aristotles_rejection_of_unqualified_reciprocity_has_a_counterinstance_in_a_just_share_not_repaying_a_prior_action:
  fixes just recompensesPriorAct :: "'a \<Rightarrow> bool"
    and fairAllotment :: "'a"
  assumes "just fairAllotment"
    "\<not> recompensesPriorAct fairAllotment"
  shows "\<not> (\<forall> a. just a \<longrightarrow> recompensesPriorAct a)"
  using assms by blast

lemma matthews_measure_for_measure_applies_to_divine_recompense_as_one_determinate_relation:
  fixes measure :: "'a \<Rightarrow> 'm"
    and recompense :: "'a \<Rightarrow> 'a"
    and act :: "'a"
  assumes "\<forall> a. measure (recompense a) = measure a"
  shows "\<exists> r. r = recompense act \<and> measure r = measure act"
  using assms by blast

lemma a_communitys_repayment_for_an_individuals_service_can_be_commutative_even_when_the_payer_is_the_whole:
  fixes paidByCommunity repaysService compensatory :: "'a \<Rightarrow> bool"
    and payment :: "'a"
  assumes "paidByCommunity payment \<and> repaysService payment"
    "\<forall> a. repaysService a \<longrightarrow> compensatory a"
  shows "paidByCommunity payment \<and> compensatory payment"
  using assms by blast

lemma taking_voluntariness_into_account_can_change_the_matter_assessed_while_preserving_a_common_standard_of_recompense:
  fixes assessedGravity :: "'a \<Rightarrow> 'g"
    and dueMeasure :: "'g \<Rightarrow> 'd"
    and willed unwilled :: "'a"
  assumes "assessedGravity willed \<noteq> assessedGravity unwilled"
    "\<forall> g h. dueMeasure g = dueMeasure h \<longrightarrow> g = h"
  shows "dueMeasure (assessedGravity willed) \<noteq> dueMeasure (assessedGravity unwilled)"
  using assms by blast

end
