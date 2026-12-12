import Scholasticism.Aquinas.GroundsOfConsecrationAndTheEndsOfCorrectionDisputed
import Scholasticism.Aquinas.SpiritualGoodsAndSale

namespace Aquinas.BuyingGivingAndTheWillToTradeASpiritualGiftDisputed

/-- II-II.100.1, arg. 1. The objector appeals to the intellectual subject of faith and the description of simony as heresy. If every outward profession of unbelief were itself inward unbelief, a case where they part company would be excluded. -/
theorem the_heresy_objection_assumes_that_outward_profession_and_inward_unbelief_are_identical
    {A : Type}
    (outwardProfession inwardUnbelief : A → Prop)
    (conduct : A)
    (sign : outwardProfession conduct)
    (inward : ¬ inwardUnbelief conduct) :
    ¬ (∀ a, outwardProfession a → inwardUnbelief a) := fun h => inward (h conduct sign)

/-- II-II.100.1, arg. 2. The objector passes from deliberate choice to malice and then to a sin against the Holy Spirit. Its reach depends on how broadly these middle terms are understood. -/
theorem if_all_deliberate_choices_were_sins_against_the_spirit_then_the_objection_would_include_every_act_of_simony
    {A : Type}
    (simony deliberate fromMalice againstSpirit : A → Prop)
    (will : ∀ a, simony a → deliberate a)
    (proposedSense : ∀ a, deliberate a → fromMalice a)
    (furtherStep : ∀ a, fromMalice a → againstSpirit a) :
    ∀ a, simony a → againstSpirit a := fun a h => furtherStep a (proposedSense a (will a h))

/-- II-II.100.1, arg. 3. The objector cites Gregory on what the kingdom costs. For a counterexample to a prohibition of sale the gift in that saying must be an actual price under the same definition of purchase. -/
theorem gregorys_language_of_buying_the_kingdom_is_a_counterexample_only_under_a_literal_price_reading
    {G : Type}
    (spiritual literalPurchase permitted : G → Prop)
    (kingdom : G)
    (spiritualGood : spiritual kingdom)
    (assumedReading : literalPurchase kingdom)
    (permittedGift : permitted kingdom) :
    ¬ (∀ g, spiritual g → literalPurchase g → ¬ permitted g) := fun h => h kingdom spiritualGood assumedReading permittedGift

/-- II-II.100.1, arg. 4. The objection distinguishes what Acts 8 recounts about Simon from what a definition includes. The reported attempt to buy leaves the assertion that a sale is recorded unsupported. -/
theorem the_attempted_purchase_in_acts_does_not_by_itself_report_a_subsequent_sale
    {P : Type}
    (reportedBuyer reportedSeller : P → Prop)
    (simon : P)
    (acts : reportedBuyer simon)
    (noSaleInNarrative : ¬ reportedSeller simon) :
    ¬ (∀ p, reportedBuyer p → reportedSeller p) := fun h => noSaleInNarrative (h simon acts)

/-- II-II.100.1, arg. 5. The objection introduces barter and other negotiated exchanges. An exchange without cash suffices to show that an exclusively cash definition has narrower scope. -/
theorem barter_is_a_counterexample_to_a_definition_restricted_to_cash_sales
    {T : Type}
    (nonGratuitous cashSale : T → Prop)
    (barter : T)
    (reciprocal : nonGratuitous barter)
    (noCash : ¬ cashSale barter) :
    ¬ (∀ t, nonGratuitous t → cashSale t) := fun h => noCash (h barter reciprocal)

/-- II-II.100.1, arg. 6. The objection rests on a proposed inclusion. Under that premise the disjunction in the definition adds no objects to the first class. -/
theorem the_additional_clause_about_attached_goods_would_be_redundant_if_every_attached_good_were_spiritual_in_itself
    {G : Type}
    (spiritual attached : G → Prop)
    (inclusion : ∀ g, attached g → spiritual g) :
    ∀ g, (spiritual g ∨ attached g) ↔ spiritual g := fun g => ⟨fun h => h.elim id (inclusion g), Or.inl⟩

/-- II-II.100.1, arg. 7. The objector attributes the immunity claim to some authors. Its example would refute a definition covering every seller only on the disputed supposition of such immunity. -/
theorem an_immunity_claim_for_the_pope_would_conflict_with_an_unqualified_definition_if_the_case_satisfied_it
    {P : Type}
    (sellsSpiritual incursSimony : P → Prop)
    (pope : P)
    (hypotheticalSale : sellsSpiritual pope)
    (allegedImmunity : ¬ incursSimony pope) :
    ¬ (∀ p, sellsSpiritual p → incursSimony p) := fun h => allegedImmunity (h pope hypotheticalSale)

/-- II-II.100.1, s. c.. The contrary cites Gregory on buying or selling. His formulation encompasses the purchaser as well as the seller with respect to the goods identified in the passage. -/
theorem gregorys_list_attributes_the_fault_to_both_sides_of_the_relevant_exchange
    {A : Type}
    (buys sells simony : A → Prop)
    (buyer seller : A)
    (purchase : buys buyer)
    (sale : sells seller)
    (gregory : ∀ a, buys a ∨ sells a → simony a) :
    simony buyer ∧ simony seller := ⟨gregory buyer (Or.inl purchase), gregory seller (Or.inr sale)⟩

/-- II-II.100.1, ad 1. Aquinas distinguishes what conduct professes from the agent’s inward judgment. He treats the attribution of heresy to the exterior sign separately from the heretical beliefs historically ascribed to Simon. -/
theorem a_sale_of_a_spiritual_gift_can_profess_ownership_outwardly_without_an_inward_act_of_unbelief
    {A : Type}
    (offersGiftAsOwner professesOwnership inwardlyDisbelieves : A → Prop)
    (act : A)
    (selling : offersGiftAsOwner act)
    (signification : ∀ a, offersGiftAsOwner a → professesOwnership a)
    (heart : ¬ inwardlyDisbelieves act) :
    professesOwnership act ∧ ¬ inwardlyDisbelieves act := ⟨signification act selling, heart⟩

/-- II-II.100.1, ad 2. Aquinas refers to his earlier treatment of sin against the Holy Spirit. The earlier argument applies where contempt actually rejects a restraining gift. Deliberate choice by itself does not supply this premise. -/
theorem choosing_a_wrong_and_rejecting_the_gifts_that_restrain_wrongdoing_are_distinct_conditions
    {G A : Type}
    (restrains rejects : G → A → Prop)
    (choiceUnrestrainedBy : A → G → Prop)
    (gift : G)
    (act : A)
    (spiritualRestraint : restrains gift act)
    (contempt : rejects gift act)
    (removal : ∀ g a, restrains g a → rejects g a → choiceUnrestrainedBy a g) :
    ∃ g, restrains g act ∧ choiceUnrestrainedBy act g := Aquinas.FaithImpenitence.contempt_can_remove_a_restraint_given_by_the_spirit restrains rejects choiceUnrestrainedBy gift act spiritualRestraint contempt removal

/-- II-II.100.1, ad 3. The reply interprets Gregory’s buying as merit and stresses the interior affection. Romans 8 supplies the incommensurability premise used here against treating present gifts as equivalent prices for future glory. -/
theorem the_incommensurability_asserted_in_romans_excludes_a_literal_purchase_of_future_glory
    {G P : Type}
    (saleable : G → Prop)
    (equivalentPrice : G → P → Prop)
    (glory : G)
    (properSale : ∀ g, saleable g → ∃ p, equivalentPrice g p)
    (romans : ∀ p, ¬ equivalentPrice glory p) :
    ¬ saleable glory := Aquinas.SpiritualGoodsAndSale.a_spiritual_gift_outside_earthly_pricing_is_not_proper_matter_for_sale saleable equivalentPrice glory properSale romans

/-- II-II.100.1, ad 4. Aquinas draws the intention to resell from a canonical source and contrasts Simon’s biblical action as buyer with Gehazi’s reception of a gift after healing in 2 Kings 5. -/
theorem a_seller_can_resemble_simons_reported_intention_and_gehazis_reported_act_in_different_respects
    {P : Type}
    (intendedSale acceptedPayment : P → Prop)
    (simon gehazi : P)
    (canon : intendedSale simon)
    (kings : acceptedPayment gehazi) :
    (∃ p, intendedSale p) ∧ ∃ p, acceptedPayment p := ⟨⟨simon, canon⟩, gehazi, kings⟩

/-- II-II.100.1, ad 5. The reply extends the contractual sense to non-gratuitous exchange. An official reassignment for an administrative reason raises a separate issue of purpose and authority. -/
theorem requiring_consideration_can_make_a_barter_non_gratuitous_even_without_a_cash_transfer
    {T : Type}
    (requiresReturn cashTransfer nonGratuitous : T → Prop)
    (barter : T)
    (exchange : requiresReturn barter)
    (noCash : ¬ cashTransfer barter)
    (contract : ∀ t, requiresReturn t → nonGratuitous t) :
    nonGratuitous barter ∧ ¬ cashTransfer barter := ⟨contract barter exchange, noCash⟩

/-- II-II.100.1, ad 6. Aquinas compares intrinsic and derivative uses to the soul living in itself and the body living through its union with it. Attachment accordingly adds a genuinely different case to the definition. -/
theorem an_associated_temporal_good_can_depend_on_a_spiritual_one_without_being_spiritual_in_itself
    {G : Type}
    (attached intrinsicallySpiritual : G → Prop)
    (temporalSupport : G)
    (connection : attached temporalSupport)
    (distinctGround : ¬ intrinsicallySpiritual temporalSupport) :
    ¬ (∀ g, attached g → intrinsicallySpiritual g) := fun h => distinctGround (h temporalSupport connection)

/-- II-II.100.1, ad 7. The reply places the pope under the same description as other stewards. A legitimate sale would require ownership of the spiritual good, and the office itself confers stewardship. -/
theorem the_popes_stewardship_depends_on_a_title_different_from_ownership_of_a_spiritual_gift
    {P G : Type}
    (administers owns maySellAsOwner : P → G → Prop)
    (pope : P)
    (gift : G)
    (office : administers pope gift)
    (title : ¬ owns pope gift)
    (saleRule : ∀ p g, maySellAsOwner p g → owns p g) :
    administers pope gift ∧ ¬ maySellAsOwner pope gift := ⟨office, fun h => title (saleRule pope gift h)⟩

end Aquinas.BuyingGivingAndTheWillToTradeASpiritualGiftDisputed
