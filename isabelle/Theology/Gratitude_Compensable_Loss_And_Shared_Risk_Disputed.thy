theory Gratitude_Compensable_Loss_And_Shared_Risk_Disputed
  imports Lending_Principal_And_The_Meaning_Of_Use_Disputed
begin

lemma the_objection_from_indemnity_uses_a_loss_incurred_by_the_lender_as_its_ground:
  fixes actualLoss canSeekIndemnity :: "'c \<Rightarrow> bool"
    and caseInPoint :: "'c"
  assumes "actualLoss caseInPoint"
    "\<forall> c. actualLoss c \<longrightarrow> canSeekIndemnity c"
  shows "canSeekIndemnity caseInPoint"
  using assms by blast

lemma a_debt_of_gratitude_becomes_a_contractual_premium_only_if_a_further_bridge_is_granted:
  fixes gratitudeDue enforceable :: "'b \<Rightarrow> bool"
    and benefit :: "'b"
  assumes "gratitudeDue benefit"
    "\<forall> b. gratitudeDue b \<longrightarrow> enforceable b"
  shows "enforceable benefit"
  using assms by blast

lemma the_objection_from_isaiah_treats_every_kind_of_gift_as_sharing_the_same_rule_of_receipt:
  fixes permittedGift :: "'g \<Rightarrow> bool"
    and freelyOffered contractedService :: "'g"
  assumes "permittedGift freelyOffered"
    "permittedGift freelyOffered \<longrightarrow> permittedGift contractedService"
  shows "permittedGift contractedService"
  using assms by blast

lemma the_analogy_from_an_exchange_of_gifts_to_a_binding_future_loan_needs_a_premise_about_reciprocity:
  fixes permitted :: "'c \<Rightarrow> bool"
    and giftExchange obligatoryFutureLoan :: "'c"
  assumes "permitted giftExchange"
    "permitted giftExchange \<longrightarrow> permitted obligatoryFutureLoan"
  shows "permitted obligatoryFutureLoan"
  using assms by blast

lemma the_argument_from_partnership_uses_transfer_of_ownership_as_a_reason_to_extend_the_partners_claim:
  fixes mayShareProfit :: "'c \<Rightarrow> bool"
    and partnership loan :: "'c"
  assumes "mayShareProfit partnership"
    "mayShareProfit partnership \<longrightarrow> mayShareProfit loan"
  shows "mayShareProfit loan"
  using assms by blast

lemma a_pledge_can_have_a_priced_use_without_showing_whether_that_use_must_reduce_the_balance:
  fixes pricedUse additionalGain :: "'c \<Rightarrow> bool"
    and pledge :: "'c"
  assumes "pricedUse pledge"
    "\<forall> c. pricedUse c \<longrightarrow> additionalGain c"
  shows "additionalGain pledge"
  using assms by blast

lemma the_objection_from_shifted_prices_identifies_a_financial_effect_without_yet_specifying_its_ground:
  fixes priceDifference chargeForLoan :: "'c \<Rightarrow> bool"
    and voluntaryReduction :: "'c"
  assumes "priceDifference voluntaryReduction"
    "\<not> chargeForLoan voluntaryReduction"
  shows "\<not> (\<forall> c. priceDifference c \<longrightarrow> chargeForLoan c)"
  using assms by blast

lemma the_description_of_the_just_person_in_ezekiel_eighteen_includes_refusal_of_a_wrongful_surplus:
  fixes takesWrongfulSurplus conformsToEzekiel :: "'c \<Rightarrow> bool"
    and transaction :: "'c"
  assumes "takesWrongfulSurplus transaction"
    "\<forall> c. conformsToEzekiel c \<longrightarrow> \<not> takesWrongfulSurplus c"
  shows "\<not> conformsToEzekiel transaction"
  using assms by blast

lemma a_loss_of_what_is_already_due_differs_from_an_uncertain_profit_not_yet_possessed:
  fixes alreadyDue uncertainFuture :: "'g \<Rightarrow> bool"
    and actualLoss forecastProfit :: "'g"
  assumes "alreadyDue actualLoss"
    "uncertainFuture forecastProfit"
    "\<forall> g. uncertainFuture g \<longrightarrow> \<not> alreadyDue g"
  shows "actualLoss \<noteq> forecastProfit"
  using assms by metis

lemma a_gift_answering_friendship_need_not_be_a_price_recoverable_under_the_loan_contract:
  fixes freelyGiven owedByLoan exactedAsPrice :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "freelyGiven gift"
    "\<not> owedByLoan gift"
    "\<forall> g. exactedAsPrice g \<longrightarrow> owedByLoan g"
  shows "freelyGiven gift \<and> \<not> exactedAsPrice gift"
  using assms by (rule a_gratuitous_gift_is_distinguished_from_a_price_exacted_for_a_loan)

lemma paid_verbal_or_manual_work_can_constitute_a_priced_service_even_when_cash_never_changes_hands:
  fixes hasMoneyValue stipulatedForLoan pricedExtra :: "'s \<Rightarrow> bool"
    and service :: "'s"
  assumes "hasMoneyValue service"
    "stipulatedForLoan service"
    "\<forall> s. hasMoneyValue s \<longrightarrow> stipulatedForLoan s \<longrightarrow> pricedExtra s"
  shows "pricedExtra service"
  using assms by blast

lemma a_reciprocal_loan_made_freely_is_distinct_from_a_contractual_right_to_demand_it:
  fixes laterLoanMade creditorCouldDemand :: "'c \<Rightarrow> bool"
    and reciprocalFavor :: "'c"
  assumes "laterLoanMade reciprocalFavor"
    "\<not> creditorCouldDemand reciprocalFavor"
  shows "\<not> (\<forall> c. laterLoanMade c \<longrightarrow> creditorCouldDemand c)"
  using assms by blast

lemma the_bearer_of_risk_can_differ_between_a_transfer_of_principal_and_a_partnership:
  fixes riskBearer :: "'c \<Rightarrow> 'p"
    and loan partnership :: "'c"
    and borrower owner :: "'p"
  assumes "riskBearer loan = borrower"
    "riskBearer partnership = owner"
    "borrower \<noteq> owner"
  shows "loan \<noteq> partnership"
  using assms by metis

lemma crediting_the_priced_use_of_a_pledge_reduces_the_outstanding_principal_by_the_same_amount:
  fixes principal useCredit :: nat assumes "useCredit \<le> principal"
  shows "principal - useCredit + useCredit = principal" using assms by simp

lemma a_voluntary_reduction_of_the_current_fair_price_yields_a_different_normative_case_from_an_exacted_premium:
  fixes priceReduced discountExacted :: "'c \<Rightarrow> bool"
    and sale :: "'c"
  assumes "priceReduced sale"
    "\<not> discountExacted sale"
  shows "\<not> (\<forall> c. priceReduced c \<longrightarrow> discountExacted c)"
  using assms by blast

end
