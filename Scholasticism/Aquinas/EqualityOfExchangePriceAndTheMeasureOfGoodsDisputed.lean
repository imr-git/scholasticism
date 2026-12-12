import Scholasticism.Aquinas.TheGravityOfIllWillAndTheMeasureOfSpokenHarmDisputed
import Scholasticism.Aquinas.JusticeInExchange

namespace Aquinas.EqualityOfExchangePriceAndTheMeasureOfGoodsDisputed

/-- II-II.77.1, arg. 1. The objection cites civil treatment of bargaining at a disparity and assumes that what the civil law tolerates settles the moral right of both parties. -/
theorem the_objection_from_civil_toleration_requires_equating_an_unpenalized_price_with_a_just_price
    {A : Type}
    (unpenalized morallyJust : A → Prop)
    (bargain : A)
    (civilCase : unpenalized bargain)
    (sufficiency : ∀ a, unpenalized a → morallyJust a) :
    morallyJust bargain := sufficiency bargain civilCase

/-- II-II.77.1, arg. 2. The objector joins Augustine’s account of a mime with Proverbs 20 about the buyer. Its argument from widespread desire to moral permission relies on a further normative premise. -/
theorem the_mimes_generalization_in_augustine_requires_widespread_desire_to_establish_natural_rightness
    {A : Type}
    (widelyDesired naturalAndRight permitted : A → Prop)
    (bargain : A)
    (observation : widelyDesired bargain)
    (bridge : ∀ a, widelyDesired a → naturalAndRight a)
    (moralRule : ∀ a, naturalAndRight a → permitted a) :
    permitted bargain := moralRule bargain (bridge bargain observation)

/-- II-II.77.1, arg. 3. The objection invokes Aristotle on utility friendship and treats the value of the benefit to the recipient as the contractual measure. The excess follows only under that transfer. -/
theorem the_objection_from_friendship_transfers_a_measure_of_gratitude_into_a_measure_of_price
    (price itemValue benefit : Nat)
    (transfer : price = benefit)
    (specialUtility : itemValue < benefit) :
    itemValue < price := by omega

/-- II-II.77.1, s. c.. The contrary cites Matthew 7. The objectionable transaction when endured as buyer must be judged by the same requirement when undertaken as seller. -/
theorem the_golden_rule_requires_the_party_to_apply_the_same_standard_when_the_roles_are_reversed
    {A : Type}
    (wouldAcceptAsBuyer mayRequireAsSeller : A → Prop)
    (priceTerm : A)
    (unwelcome : ¬ wouldAcceptAsBuyer priceTerm)
    (reciprocity : ∀ a, mayRequireAsSeller a → wouldAcceptAsBuyer a) :
    ¬ mayRequireAsSeller priceTerm := fun h => unwelcome (reciprocity priceTerm h)

/-- II-II.77.1, ad 1. Two admitted prices and a price outside the range. -/
theorem a_nontrivial_interval_of_reasonable_estimation_need_not_select_one_unique_just_price
    (lower upper : Nat) (width : lower < upper) :
    (∃ p q : Nat, lower ≤ p ∧ p ≤ upper ∧ lower ≤ q ∧ q ≤ upper ∧ p ≠ q) ∧
    ¬ (upper + 1 ≤ upper) := by
  refine ⟨⟨lower, upper, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩

/-- II-II.77.1, ad 2. Augustine supplies a counterexample to universal desire to buy as cheaply as ignorance permits. The book buyer voluntarily offered what the book was worth. -/
theorem augustines_buyer_who_pays_the_fair_value_of_an_underpriced_book_refutes_the_mimes_universal
    {P : Type}
    (exploitedUndervaluation paidFairValue : P → Prop)
    (buyer : P)
    (book : paidFairValue buyer)
    (justice : ¬ exploitedUndervaluation buyer) :
    paidFairValue buyer ∧ ¬ (∀ p, exploitedUndervaluation p) := ⟨book, fun h => justice (h buyer)⟩

/-- II-II.77.1, ad 3. The reply distinguishes the measure of exchange from the measure of gratitude for benefits in utility friendship. The earlier sale case identifies a benefit that does not arise from loss to the seller. -/
theorem the_extra_benefit_of_a_buyer_is_not_by_itself_a_compensable_loss_of_the_seller
    {G : Type}
    (buyerBenefit sellerLoss chargeableOnLoss : G → Prop)
    (extra : G)
    (circumstances : buyerBenefit extra)
    (sellerUnharmed : ¬ sellerLoss extra)
    (compensation : ∀ g, chargeableOnLoss g → sellerLoss g) :
    buyerBenefit extra ∧ ¬ chargeableOnLoss extra := Aquinas.JusticeInExchange.the_buyers_special_advantage_is_distinct_from_a_loss_suffered_by_the_seller buyerBenefit sellerLoss chargeableOnLoss extra circumstances sellerUnharmed compensation

/-- II-II.77.2, arg. 1. The objector uses suitability for vessels to assimilate an imitation to genuine metal. The move requires that the specified use fix the nature promised in the sale. -/
theorem the_objection_from_alchemical_metal_treats_suitability_for_one_use_as_sufficient_identity_of_the_thing_sold
    {G : Type}
    (canMakeVessel satisfiesPromisedKind : G → Prop)
    (material : G)
    (use : canMakeVessel material)
    (sufficiency : ∀ g, canMakeVessel g → satisfiesPromisedKind g) :
    satisfiesPromisedKind material := sufficiency material use

/-- II-II.77.2, arg. 2. The objection notes Aristotle’s observation that measures vary between places. It treats that variation as precluding a determinate local standard. -/
theorem difference_between_regional_units_does_not_by_itself_make_the_quantity_delivered_unknowable
    {L : Type}
    (unitSize : L → Nat)
    (one other : L)
    (localVariation : unitSize one ≠ unitSize other) :
    ¬ (∀ x y, unitSize x = unitSize y) := fun h => localVariation (h one other)

/-- II-II.77.2, arg. 3. The objector points to a lack of expert knowledge of all qualities. Knowing a relevant use need not entail universal expertise. -/
theorem ignorance_of_all_qualities_is_distinct_from_knowing_the_particular_quality_relevant_to_a_sale
    {Q : Type}
    (known : Q → Prop)
    (relevant obscure : Q)
    (knowsUse : known relevant)
    (limitedExpertise : ¬ known obscure) :
    known relevant ∧ ¬ (∀ q, known q) := ⟨knowsUse, fun h => limitedExpertise (h obscure)⟩

/-- II-II.77.2, s. c.. The contrary cites Ambrose on truth, deceit and damage. A deceptive representation with unjust loss contradicts either of the cited moral conditions. -/
theorem ambroses_rule_joins_truth_in_the_contract_to_the_avoidance_of_unjust_loss
    {A : Type}
    (deceptive unjustLoss fair : A → Prop)
    (sale : A)
    (misrepresentation : deceptive sale)
    (injury : unjustLoss sale)
    (fairExchange : ∀ a, fair a → ¬ deceptive a ∧ ¬ unjustLoss a) :
    deceptive sale ∧ ¬ fair sale := ⟨misrepresentation, fun h => (fairExchange sale h).2 injury⟩

/-- II-II.77.2, ad 1. Aquinas distinguishes a material falsely described as gold from the conditional case of an art genuinely producing gold through natural causes. Claims about medieval medicine play no part in the proof. -/
theorem production_by_art_does_not_entail_that_an_article_fails_to_have_the_nature_under_which_it_is_sold
    {G : Type}
    (producedByArt genuine correctlyDescribed : G → Prop)
    (material : G)
    (art : producedByArt material)
    (conditionalCase : genuine material)
    (truthfulKind : ∀ g, genuine g → correctlyDescribed g) :
    producedByArt material ∧ correctlyDescribed material := ⟨art, truthfulKind material conditionalCase⟩

/-- II-II.77.2, ad 2. Equality after conversion between local measures. -/
theorem different_local_units_can_measure_the_same_quantity_when_unit_sizes_are_accounted_for
    (count : Nat) : count * 2 = (2 * count) * 1 := by omega

/-- II-II.77.2, ad 3. Aquinas invokes Augustine to distinguish valuation in exchange from a hierarchy of natures. A counter-ordering of two goods suffices to separate the scales. -/
theorem market_valuation_by_human_use_does_not_amount_to_an_ordering_by_the_metaphysical_grade_of_natures
    {G : Type}
    (valuation naturalGrade : G → Nat)
    (one other : G)
    (marketOrder : valuation one < valuation other)
    (differentOrder : naturalGrade other < naturalGrade one) :
    ¬ (∀ x y, valuation x < valuation y → naturalGrade x < naturalGrade y) := fun h => Nat.lt_asymm differentOrder (h one other marketOrder)

end Aquinas.EqualityOfExchangePriceAndTheMeasureOfGoodsDisputed
