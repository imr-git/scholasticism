theory Disclosure_Present_Value_And_The_End_Of_Trade_Disputed
  imports Equality_Of_Exchange_Price_And_The_Measure_Of_Goods_Disputed
begin

lemma a_buyers_freedom_to_decide_is_distinct_from_knowing_the_condition_needed_for_the_decision:
  fixes voluntary knowsDefect :: "'c \<Rightarrow> bool"
    and purchase :: "'c"
  assumes "voluntary purchase"
    "\<not> knowsDefect purchase"
  shows "\<not> (\<forall> c. voluntary c \<longrightarrow> knowsDefect c)"
  using assms by blast

lemma the_quotation_from_cicero_requires_treating_risk_to_the_sale_as_sufficient_reason_to_avoid_disclosure:
  fixes impedesSale needNotDisclose :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "impedesSale caseInPoint"
    "\<forall> c. impedesSale c \<longrightarrow> needNotDisclose c"
  shows "needNotDisclose caseInPoint"
  using assms by blast

lemma the_analogy_with_unsolicited_advice_depends_on_treating_the_seller_as_a_disinterested_bystander:
  fixes merelyUnsolicitedAdvice disclosureDue :: "'c \<Rightarrow> bool"
    and sale :: "'c"
  assumes "merelyUnsolicitedAdvice sale"
    "\<forall> c. merelyUnsolicitedAdvice c \<longrightarrow> \<not> disclosureDue c"
  shows "\<not> disclosureDue sale"
  using assms by blast

lemma the_grain_market_objection_needs_all_price_relevant_information_to_have_the_same_status:
  fixes priceRelevant mustDisclose :: "'c \<Rightarrow> bool"
    and defect news :: "'c"
  assumes "priceRelevant defect"
    "priceRelevant news"
    "\<not> mustDisclose news"
  shows "priceRelevant defect \<and> \<not> (\<forall> c. priceRelevant c \<longrightarrow> mustDisclose c)"
  using assms by blast

lemma ambroses_account_of_contractual_fairness_requires_disclosing_defects_that_expose_an_unaware_buyer_to_danger:
  fixes dangerous buyerUnaware disclosureDue :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "dangerous good"
    "buyerUnaware good"
    "\<forall> g. dangerous g \<longrightarrow> buyerUnaware g \<longrightarrow> disclosureDue g"
  shows "disclosureDue good"
  using assms by (rule an_undisclosed_dangerous_defect_can_deprive_the_buyer_of_a_safe_choice)

lemma a_buyers_undisclosed_ignorance_of_a_hidden_condition_defeats_the_claim_that_judgment_was_fully_entrusted_to_them:
  fixes buyerKnowsCondition informedJudgmentPossible :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "\<not> buyerKnowsCondition good"
    "\<forall> g. informedJudgmentPossible g \<longrightarrow> buyerKnowsCondition g"
  shows "\<not> informedJudgmentPossible good"
  using assms by blast

lemma disclosure_of_a_defect_to_the_prospective_buyer_allows_good_and_bad_features_to_be_considered_together:
  fixes hasDefect hasUsefulFeature faithfullyDescribed :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "hasDefect good"
    "hasUsefulFeature good"
    "faithfullyDescribed good"
  shows "\<exists> g. hasDefect g \<and> hasUsefulFeature g \<and> faithfullyDescribed g"
  using assms by blast

lemma creating_a_risk_to_another_changes_the_question_from_general_advice_to_a_particular_duty:
  fixes createsRisk canPreventByTelling disclosureDue :: "'a \<Rightarrow> bool"
    and offer :: "'a"
  assumes "createsRisk offer"
    "canPreventByTelling offer"
    "\<forall> a. createsRisk a \<longrightarrow> canPreventByTelling a \<longrightarrow> disclosureDue a"
  shows "disclosureDue offer"
  using assms by blast

lemma a_present_defect_and_a_future_change_of_market_conditions_can_be_distinguished_even_when_the_amount_of_the_change_is_equal:
  fixes presentValue currentPrice futureValue :: "nat"
  assumes "currentPrice = presentValue"
    "futureValue < presentValue"
  shows "currentPrice = presentValue \<and> futureValue < currentPrice"
  using assms by arith

lemma the_temples_merchants_in_the_objection_are_identified_with_trading_for_gain_as_the_final_end:
  fixes fallsUnderCensure rightful :: "'a \<Rightarrow> bool"
    and sale :: "'a"
  assumes "fallsUnderCensure sale"
    "\<forall> a. fallsUnderCensure a \<longrightarrow> \<not> rightful a"
  shows "\<not> rightful sale"
  using assms by blast

lemma a_higher_resale_price_forces_an_inequality_only_if_one_value_is_held_fixed_across_both_sales:
  fixes purchase resale fixedValue :: "nat"
  assumes "purchase < resale"
  shows "purchase < fixedValue \<or> fixedValue < resale"
  using assms by arith

lemma jeromes_warning_to_a_cleric_does_not_on_its_own_establish_a_general_prohibition_for_all_traders:
  fixes restrictedInOffice prohibitedForEveryone :: "'p \<Rightarrow> bool"
    and cleric :: "'p"
  assumes "restrictedInOffice cleric"
    "\<forall> p. restrictedInOffice p \<longrightarrow> prohibitedForEveryone p"
  shows "prohibitedForEveryone cleric"
  using assms by blast

lemma augustine_distinguishes_the_merchants_personal_vice_from_the_activity_of_trade:
  fixes trade involvesDishonesty :: "'a \<Rightarrow> bool"
    and uprightSale :: "'a"
  assumes "trade uprightSale"
    "\<not> involvesDishonesty uprightSale"
  shows "\<not> (\<forall> a. trade a \<longrightarrow> involvesDishonesty a)"
  using assms by blast

lemma profit_can_be_sought_as_compensation_for_labor_that_serves_a_further_good:
  fixes seeksProfit servesCommunity treatsProfitAsUltimate :: "'a \<Rightarrow> bool"
    and trade :: "'a"
  assumes "seeksProfit trade"
    "servesCommunity trade"
    "\<not> treatsProfitAsUltimate trade"
  shows "\<exists> a. seeksProfit a \<and> servesCommunity a \<and> \<not> treatsProfitAsUltimate a"
  using assms by (rule a_traders_gain_can_be_ordered_to_support_or_public_service)

lemma two_sales_can_both_match_their_current_values_even_though_the_later_price_is_higher:
  fixes initial increase :: nat assumes "0 < increase"
  shows "\<exists>purchase resale :: nat. purchase = initial \<and> resale = initial + increase \<and> purchase < resale"
  using assms by auto

lemma the_medieval_clerical_restriction_leaves_ordinary_exchange_for_lifes_necessities_open:
  fixes forSubsistence permittedInOffice :: "'a \<Rightarrow> bool"
    and ordinaryExchange :: "'a"
  assumes "forSubsistence ordinaryExchange"
    "\<forall> a. forSubsistence a \<longrightarrow> permittedInOffice a"
  shows "\<exists> a. forSubsistence a \<and> permittedInOffice a"
  using assms by blast

end
