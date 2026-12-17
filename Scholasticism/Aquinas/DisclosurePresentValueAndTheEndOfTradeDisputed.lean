import Scholasticism.Aquinas.EqualityOfExchangePriceAndTheMeasureOfGoodsDisputed

namespace Aquinas.DisclosurePresentValueAndTheEndOfTradeDisputed

/-- II-II.77.3, arg. 1. The first objection places the judgment with a willing buyer. A voluntary choice and lack of knowledge of a relevant defect can occur together. -/
theorem a_buyers_freedom_to_decide_is_distinct_from_knowing_the_condition_needed_for_the_decision
    {C : Type}
    (voluntary knowsDefect : C → Prop)
    (purchase : C)
    (choice : voluntary purchase)
    (hidden : ¬ knowsDefect purchase) :
    ¬ (∀ c, voluntary c → knowsDefect c) := fun h => hidden (h purchase choice)

/-- II-II.77.3, arg. 2. The objection cites a character in Cicero on what a public advertisement might do to a sale. Moral permission needs an additional premise about that commercial inconvenience. -/
theorem the_quotation_from_cicero_requires_treating_risk_to_the_sale_as_sufficient_reason_to_avoid_disclosure
    {C : Type}
    (impedesSale needNotDisclose : C → Prop)
    (caseInPoint : C)
    (commercialRisk : impedesSale caseInPoint)
    (proposedPrinciple : ∀ c, impedesSale c → needNotDisclose c) :
    needNotDisclose caseInPoint := proposedPrinciple caseInPoint commercialRisk

/-- II-II.77.3, arg. 3. The objection compares a seller to someone not universally obliged to give advice. Its inference treats the seller’s offering the thing as irrelevant to that duty. -/
theorem the_analogy_with_unsolicited_advice_depends_on_treating_the_seller_as_a_disinterested_bystander
    {C : Type}
    (merelyUnsolicitedAdvice disclosureDue : C → Prop)
    (sale : C)
    (classification : merelyUnsolicitedAdvice sale)
    (limit : ∀ c, merelyUnsolicitedAdvice c → ¬ disclosureDue c) :
    ¬ disclosureDue sale := limit sale classification

/-- II-II.77.3, arg. 4. The objector compares an expected later arrival of grain with a present defect. Their common effect on a possible price does not yet establish one duty of disclosure. -/
theorem the_grain_market_objection_needs_all_price_relevant_information_to_have_the_same_status
    {C : Type}
    (priceRelevant mustDisclose : C → Prop)
    (defect news : C)
    (one : priceRelevant defect)
    (other : priceRelevant news)
    (reportedException : ¬ mustDisclose news) :
    priceRelevant defect ∧ ¬ (∀ c, priceRelevant c → mustDisclose c) := ⟨one, fun h => reportedException (h news other)⟩

/-- II-II.77.3, s. c.. The contrary cites Ambrose on disclosure. The earlier sale argument derives a duty where danger and the buyer’s lack of awareness coincide. -/
theorem ambroses_account_of_contractual_fairness_requires_disclosing_defects_that_expose_an_unaware_buyer_to_danger
    {G : Type}
    (dangerous buyerUnaware disclosureDue : G → Prop)
    (good : G)
    (defect : dangerous good)
    (hiddenFromBuyer : buyerUnaware good)
    (safeguard : ∀ g, dangerous g → buyerUnaware g → disclosureDue g) :
    disclosureDue good := Aquinas.JusticeInExchange.an_undisclosed_dangerous_defect_can_deprive_the_buyer_of_a_safe_choice dangerous buyerUnaware disclosureDue good defect hiddenFromBuyer safeguard

/-- II-II.77.3, ad 1. Aquinas invokes Aristotle on judging what one knows. Offering a choice while depriving the buyer of a needed fact leaves the judgment incomplete. -/
theorem a_buyers_undisclosed_ignorance_of_a_hidden_condition_defeats_the_claim_that_judgment_was_fully_entrusted_to_them
    {G : Type}
    (buyerKnowsCondition informedJudgmentPossible : G → Prop)
    (good : G)
    (hidden : ¬ buyerKnowsCondition good)
    (criterion : ∀ g, informedJudgmentPossible g → buyerKnowsCondition g) :
    ¬ informedJudgmentPossible good := fun h => hidden (criterion good h)

/-- II-II.77.3, ad 2. The reply distinguishes an isolated public announcement from the information owed in the particular transaction. A single article can have a defect and genuine useful features. -/
theorem disclosure_of_a_defect_to_the_prospective_buyer_allows_good_and_bad_features_to_be_considered_together
    {G : Type}
    (hasDefect hasUsefulFeature faithfullyDescribed : G → Prop)
    (good : G)
    (defect : hasDefect good)
    (benefit : hasUsefulFeature good)
    (completeAccount : faithfullyDescribed good) :
    ∃ g, hasDefect g ∧ hasUsefulFeature g ∧ faithfullyDescribed g := ⟨good, defect, benefit, completeAccount⟩

/-- II-II.77.3, ad 3. The reply grants that one is not bound to counsel everyone on every matter. It distinguishes a case where one’s own action would otherwise occasion harm. -/
theorem creating_a_risk_to_another_changes_the_question_from_general_advice_to_a_particular_duty
    {A : Type}
    (createsRisk canPreventByTelling disclosureDue : A → Prop)
    (offer : A)
    (ownAct : createsRisk offer)
    (capacity : canPreventByTelling offer)
    (prevention : ∀ a, createsRisk a → canPreventByTelling a → disclosureDue a) :
    disclosureDue offer := prevention offer ownAct capacity

/-- II-II.77.3, ad 4. The reply assesses the present condition of the good separately from a later change expected when other merchants arrive. A strictly lower future price need not imply a defect in the good now sold. -/
theorem a_present_defect_and_a_future_change_of_market_conditions_can_be_distinguished_even_when_the_amount_of_the_change_is_equal
    (presentValue currentPrice futureValue : Nat)
    (fairNow : currentPrice = presentValue)
    (expectedChange : futureValue < presentValue) :
    currentPrice = presentValue ∧ futureValue < currentPrice := by omega

/-- II-II.77.4, arg. 1. The objection cites a passage attributed to Chrysostom and Cassiodorus on the merchants. Its inference requires classifying the particular trade under the censured practice. -/
theorem the_temples_merchants_in_the_objection_are_identified_with_trading_for_gain_as_the_final_end
    {A : Type}
    (fallsUnderCensure rightful : A → Prop)
    (sale : A)
    (reading : fallsUnderCensure sale)
    (textualCensure : ∀ a, fallsUnderCensure a → ¬ rightful a) :
    ¬ rightful sale := fun h => textualCensure sale reading h

/-- II-II.77.4, arg. 2. The objection says either the first purchase was too low or resale too high. In a model with one fixed fair value this disjunction does follow. -/
theorem a_higher_resale_price_forces_an_inequality_only_if_one_value_is_held_fixed_across_both_sales
    (purchase resale fixedValue : Nat)
    (increase : purchase < resale) :
    purchase < fixedValue ∨ fixedValue < resale := by omega

/-- II-II.77.4, arg. 3. The objection quotes Jerome and assumes conduct restricted in one office must be wrong for everyone. A historical vocational restriction needs an additional generalization to reach that conclusion. -/
theorem jeromes_warning_to_a_cleric_does_not_on_its_own_establish_a_general_prohibition_for_all_traders
    {P : Type}
    (restrictedInOffice prohibitedForEveryone : P → Prop)
    (cleric : P)
    (jerome : restrictedInOffice cleric)
    (generalization : ∀ p, restrictedInOffice p → prohibitedForEveryone p) :
    prohibitedForEveryone cleric := generalization cleric jerome

/-- II-II.77.4, s. c.. The contrary cites Augustine on falsehood and acquisitiveness as faults of the person, allowing a trader who exercises the activity without those faults. -/
theorem augustine_distinguishes_the_merchants_personal_vice_from_the_activity_of_trade
    {A : Type}
    (trade involvesDishonesty : A → Prop)
    (uprightSale : A)
    (practice : trade uprightSale)
    (honest : ¬ involvesDishonesty uprightSale) :
    ¬ (∀ a, trade a → involvesDishonesty a) := fun h => honest (h uprightSale practice)

/-- II-II.77.4, ad 1. The reply restricts Chrysostom’s censure to making gain ultimate. The earlier distinction supplies an instance of earning a return while serving the community. -/
theorem profit_can_be_sought_as_compensation_for_labor_that_serves_a_further_good
    {A : Type}
    (seeksProfit servesCommunity treatsProfitAsUltimate : A → Prop)
    (trade : A)
    (earnings : seeksProfit trade)
    (supply : servesCommunity trade)
    (furtherEnd : ¬ treatsProfitAsUltimate trade) :
    ∃ a, seeksProfit a ∧ servesCommunity a ∧ ¬ treatsProfitAsUltimate a := Aquinas.JusticeInExchange.a_traders_gain_can_be_ordered_to_support_or_public_service seeksProfit servesCommunity treatsProfitAsUltimate trade earnings supply furtherEnd

/-- II-II.77.4, ad 2. Fair valuation at two distinct dates. -/
theorem two_sales_can_both_match_their_current_values_even_though_the_later_price_is_higher
    (initial increase : Nat) (positive : 0 < increase) :
    ∃ (purchase resale : Nat), purchase = initial ∧ resale = initial + increase ∧ purchase < resale :=
  ⟨initial, initial + increase, rfl, rfl, by omega⟩

/-- II-II.77.4, ad 3. The reply invokes 2 Timothy 2 about secular preoccupation. It distinguishes that concern from exchange needed for subsistence. -/
theorem the_medieval_clerical_restriction_leaves_ordinary_exchange_for_lifes_necessities_open
    {A : Type}
    (forSubsistence permittedInOffice : A → Prop)
    (ordinaryExchange : A)
    (need : forSubsistence ordinaryExchange)
    (distinction : ∀ a, forSubsistence a → permittedInOffice a) :
    ∃ a, forSubsistence a ∧ permittedInOffice a := ⟨ordinaryExchange, need, distinction ordinaryExchange need⟩

end Aquinas.DisclosurePresentValueAndTheEndOfTradeDisputed
