import Scholasticism.Aquinas.LendingPrincipalAndTheMeaningOfUseDisputed

namespace Aquinas.GratitudeCompensableLossAndSharedRiskDisputed

/-- II-II.78.2, arg. 1. The objection takes the protection of the lender against actual damage as its premise. It does not yet distinguish this claim from a price stipulated merely for the loan. -/
theorem the_objection_from_indemnity_uses_a_loss_incurred_by_the_lender_as_its_ground
    {C : Type}
    (actualLoss canSeekIndemnity : C → Prop)
    (caseInPoint : C)
    (loss : actualLoss caseInPoint)
    (restitution : ∀ c, actualLoss c → canSeekIndemnity c) :
    canSeekIndemnity caseInPoint := restitution caseInPoint loss

/-- II-II.78.2, arg. 2. The objection invokes Aristotle on gratitude and treats what is fitting to give as enforceable by a definite bargain. -/
theorem a_debt_of_gratitude_becomes_a_contractual_premium_only_if_a_further_bridge_is_granted
    {B : Type}
    (gratitudeDue enforceable : B → Prop)
    (benefit : B)
    (friendship : gratitudeDue benefit)
    (proposedTransfer : ∀ b, gratitudeDue b → enforceable b) :
    enforceable benefit := proposedTransfer benefit friendship

/-- II-II.78.2, arg. 3. The gloss on Isaiah 33 names gifts of hand, speech and service. The argument needs the mode of giving to have no relevance to what may be received. -/
theorem the_objection_from_isaiah_treats_every_kind_of_gift_as_sharing_the_same_rule_of_receipt
    {G : Type}
    (permittedGift : G → Prop)
    (freelyOffered contractedService : G)
    (gratitude : permittedGift freelyOffered)
    (generalization : permittedGift freelyOffered → permittedGift contractedService) :
    permittedGift contractedService := generalization gratitude

/-- II-II.78.2, arg. 4. The objector assumes that giving for a gift and binding another to lend for a loan stand in the same normative relation. -/
theorem the_analogy_from_an_exchange_of_gifts_to_a_binding_future_loan_needs_a_premise_about_reciprocity
    {C : Type}
    (permitted : C → Prop)
    (giftExchange obligatoryFutureLoan : C)
    (firstCase : permitted giftExchange)
    (analogy : permitted giftExchange → permitted obligatoryFutureLoan) :
    permitted obligatoryFutureLoan := analogy firstCase

/-- II-II.78.2, arg. 5. The objector compares a lender who transfers ownership with a partner who commits capital and remains a proprietor. The conclusion requires extending the partner’s entitlement across that change. -/
theorem the_argument_from_partnership_uses_transfer_of_ownership_as_a_reason_to_extend_the_partners_claim
    {C : Type}
    (mayShareProfit : C → Prop)
    (partnership loan : C)
    (commonEnterprise : mayShareProfit partnership)
    (proposedExtension : mayShareProfit partnership → mayShareProfit loan) :
    mayShareProfit loan := proposedExtension commonEnterprise

/-- II-II.78.2, arg. 6. The objector notes that land or a house pledged as security can yield something of value. The inference to a net premium needs a further premise about who receives the benefit. -/
theorem a_pledge_can_have_a_priced_use_without_showing_whether_that_use_must_reduce_the_balance
    {C : Type}
    (pricedUse additionalGain : C → Prop)
    (pledge : C)
    (asset : pricedUse pledge)
    (transfer : ∀ c, pricedUse c → additionalGain c) :
    additionalGain pledge := transfer pledge asset

/-- II-II.78.2, arg. 7. The objector notes a difference between an earlier and later price and asks whether it is a price for credit. A difference in amount alone does not settle what produced it. -/
theorem the_objection_from_shifted_prices_identifies_a_financial_effect_without_yet_specifying_its_ground
    {C : Type}
    (priceDifference chargeForLoan : C → Prop)
    (voluntaryReduction : C)
    (differentAmounts : priceDifference voluntaryReduction)
    (noPremium : ¬ chargeForLoan voluntaryReduction) :
    ¬ (∀ c, priceDifference c → chargeForLoan c) := fun h => noPremium (h voluntaryReduction differentAmounts)

/-- II-II.78.2, s. c.. The contrary takes Ezekiel 18 as including an excess as well as what is named usury. Its reading rules out that gain under both descriptions. -/
theorem the_description_of_the_just_person_in_ezekiel_eighteen_includes_refusal_of_a_wrongful_surplus
    {C : Type}
    (takesWrongfulSurplus conformsToEzekiel : C → Prop)
    (transaction : C)
    (excess : takesWrongfulSurplus transaction)
    (text : ∀ c, conformsToEzekiel c → ¬ takesWrongfulSurplus c) :
    ¬ conformsToEzekiel transaction := fun h => text transaction h excess

/-- II-II.78.2, ad 1. Aquinas allows compensation for a loss of something the lender should have had and distinguishes an uncertain future profit. The omitted profit is not known to have accrued. -/
theorem a_loss_of_what_is_already_due_differs_from_an_uncertain_profit_not_yet_possessed
    {G : Type}
    (alreadyDue uncertainFuture : G → Prop)
    (actualLoss forecastProfit : G)
    (presentClaim : alreadyDue actualLoss)
    (estimate : uncertainFuture forecastProfit)
    (contingency : ∀ g, uncertainFuture g → ¬ alreadyDue g) :
    actualLoss ≠ forecastProfit := fun h => contingency forecastProfit estimate (h ▸ presentClaim)

/-- II-II.78.2, ad 2. The reply distinguishes a debt of friendship from a fixed civil obligation. The earlier gift theorem identifies an instance given without a contractual debt. -/
theorem a_gift_answering_friendship_need_not_be_a_price_recoverable_under_the_loan_contract
    {G : Type}
    (freelyGiven owedByLoan exactedAsPrice : G → Prop)
    (gift : G)
    (generosity : freelyGiven gift)
    (noDebt : ¬ owedByLoan gift)
    (bargain : ∀ g, exactedAsPrice g → owedByLoan g) :
    freelyGiven gift ∧ ¬ exactedAsPrice gift := Aquinas.JusticeAndLoans.a_gratuitous_gift_is_distinguished_from_a_price_exacted_for_a_loan freelyGiven owedByLoan exactedAsPrice gift generosity noDebt bargain

/-- II-II.78.2, ad 3. The reply classifies contracted service by its monetary measurability, while goodwill remains distinct from the price of a service. The proof concerns the priced service. -/
theorem paid_verbal_or_manual_work_can_constitute_a_priced_service_even_when_cash_never_changes_hands
    {S : Type}
    (hasMoneyValue stipulatedForLoan pricedExtra : S → Prop)
    (service : S)
    (work : hasMoneyValue service)
    (agreement : stipulatedForLoan service)
    (equivalence : ∀ s, hasMoneyValue s → stipulatedForLoan s → pricedExtra s) :
    pricedExtra service := equivalence service work agreement

/-- II-II.78.2, ad 4. Aquinas distinguishes a later loan arising spontaneously from goodwill from the saleable present right to compel a future loan. -/
theorem a_reciprocal_loan_made_freely_is_distinct_from_a_contractual_right_to_demand_it
    {C : Type}
    (laterLoanMade creditorCouldDemand : C → Prop)
    (reciprocalFavor : C)
    (futureGift : laterLoanMade reciprocalFavor)
    (spontaneous : ¬ creditorCouldDemand reciprocalFavor) :
    ¬ (∀ c, laterLoanMade c → creditorCouldDemand c) := fun h => spontaneous (h reciprocalFavor futureGift)

/-- II-II.78.2, ad 5. The reply attributes the risk of a consumptive loan to the borrower and an investment’s risk to the owner participating in a partnership. The bearer of risk separates the two transactions. -/
theorem the_bearer_of_risk_can_differ_between_a_transfer_of_principal_and_a_partnership
    {C P : Type}
    (riskBearer : C → P)
    (loan partnership : C)
    (borrower owner : P)
    (loanRisk : riskBearer loan = borrower)
    (partnershipRisk : riskBearer partnership = owner)
    (persons : borrower ≠ owner) :
    loan ≠ partnership := fun h => persons (loanRisk.symm.trans ((congrArg riskBearer h).trans partnershipRisk))

/-- II-II.78.2, ad 6. The use of pledged property offsets part of the principal. -/
theorem crediting_the_priced_use_of_a_pledge_reduces_the_outstanding_principal_by_the_same_amount
    (principal useCredit : Nat) (limited : useCredit ≤ principal) :
    (principal - useCredit) + useCredit = principal := by omega

/-- II-II.78.2, ad 7. The reply distinguishes what the buyer exacts as the price of an advance from a seller’s voluntary discount. Arithmetic alone cannot identify an obligation to concede the reduction. -/
theorem a_voluntary_reduction_of_the_current_fair_price_yields_a_different_normative_case_from_an_exacted_premium
    {C : Type}
    (priceReduced discountExacted : C → Prop)
    (sale : C)
    (lowerPrice : priceReduced sale)
    (voluntary : ¬ discountExacted sale) :
    ¬ (∀ c, priceReduced c → discountExacted c) := fun h => voluntary (h sale lowerPrice)

end Aquinas.GratitudeCompensableLossAndSharedRiskDisputed
