import Scholasticism.Aquinas.BuyingGivingAndTheWillToTradeASpiritualGiftDisputed
import Scholasticism.Aquinas.TertiaBaptismalRite
import Scholasticism.Aquinas.SupplementMarriage

namespace Aquinas.ThePriceOfGraceAndTheSupportOfAMinisterDisputed

/-- II-II.100.2, arg. 1. The objector explicitly refers forward to the Third Part for baptism as the entry sacrament. The later argument orders regeneration before growth and growth before eucharistic fulfillment. This establishes priority in that order, leaving the disputed inference to a price open. -/
theorem the_gateway_argument_places_baptism_before_the_eucharist_without_yet_authorizing_a_price
    {E : Type}
    (baptism confirmation eucharist : E)
    (beforeByNature : E → E → Prop)
    (entry : beforeByNature baptism confirmation)
    (growth : beforeByNature confirmation eucharist)
    (sequence : ∀ x y z, beforeByNature x y → beforeByNature y z → beforeByNature x z) :
    beforeByNature baptism eucharist := Aquinas.Tertia.generation_precedes_growth_and_growth_precedes_the_perfection_of_an_end E baptism confirmation eucharist beforeByNature entry growth sequence

/-- II-II.100.2, arg. 2. The objector argues from payments associated with Mass. To make that practice an example of selling a sacrament requires classifying the receipt as the price of consecration. -/
theorem the_objection_about_a_stipend_for_mass_treats_receipt_as_payment_of_the_price_of_consecration
    {A : Type}
    (stipendForMass priceOfConsecration sale : A → Prop)
    (transfer : A)
    (stipend : stipendForMass transfer)
    (equation : ∀ a, stipendForMass a → priceOfConsecration a)
    (priceGround : ∀ a, priceOfConsecration a → sale a) :
    sale transfer := priceGround transfer (equation transfer stipend)

/-- II-II.100.2, arg. 3. The objector refers to a payment occurring in connection with absolution. To infer a sale from that coincidence one must treat the payment as the price of the absolution. -/
theorem a_payment_made_when_an_excommunication_is_lifted_does_not_identify_its_ground
    {A : Type}
    (accompaniesAbsolution isPrice : A → Prop)
    (penalty : A)
    (concurrent : accompaniesAbsolution penalty)
    (forPriorFault : ¬ isPrice penalty) :
    ¬ (∀ a, accompaniesAbsolution a → isPrice a) := fun h => forPriorFault (h penalty concurrent)

/-- II-II.100.2, arg. 4. The objector uses Augustine’s historical example to generalize about gifts at ordinations and consecrations. A contrary binding norm would limit this inference from the existence of a practice. -/
theorem the_appeal_to_custom_requires_the_kind_of_case_to_be_one_in_which_custom_can_change_the_rule
    {A : Type}
    (customary licit : A → Prop)
    (practice : A)
    (observed : customary practice)
    (generalization : ∀ a, customary a → licit a) :
    licit practice := generalization practice observed

/-- II-II.100.2, arg. 5. The objection says one may pay to remove an unjust obstruction. Its application to obtaining an office requires counting the payment in dispute as protection of a right already held. -/
theorem removing_an_obstacle_and_buying_the_right_to_an_office_would_need_to_have_the_same_title
    {A : Type}
    (protectsExistingRight permissible : A → Prop)
    (payment : A)
    (allegedTitle : protectsExistingRight payment)
    (protectiveRule : ∀ a, protectsExistingRight a → permissible a) :
    permissible payment := protectiveRule payment allegedTitle

/-- II-II.100.2, arg. 6. The objection infers a general permission from temporal gifts made in connection with marriage. The inference to sale requires identifying their ground specifically as purchase of the sacrament. -/
theorem a_transfer_connected_with_marriage_counts_as_a_sacramental_price_only_under_the_relevant_description
    {T : Type}
    (givenAtMarriage buysSacrament : T → Prop)
    (familyGift : T)
    (connection : givenAtMarriage familyGift)
    (naturalTitle : ¬ buysSacrament familyGift) :
    ¬ (∀ t, givenAtMarriage t → buysSacrament t) := fun h => naturalTitle (h familyGift connection)

/-- II-II.100.2, s. c.. Aquinas invokes a canon assigning a consequence to the minister who consecrates for money. Its hypothesis is the exchange, which is stronger than the giving of support independently of the rite. -/
theorem the_cited_rule_concerns_consecration_conferred_for_a_price
    {P : Type}
    (consecratesForPrice fallsUnderCanon : P → Prop)
    (minister : P)
    (stipulation : consecratesForPrice minister)
    (canon : ∀ p, consecratesForPrice p → fallsUnderCanon p) :
    fallsUnderCanon minister := canon minister stipulation

/-- II-II.100.2, ad 1. The answer concerning the child relies on the ability of a lay person to baptize in necessity. The Third Part makes this reason explicit. Separate passages in the reply concern physical water and the adult’s desire for baptism. -/
theorem necessity_allows_a_lay_minister_in_the_case_where_the_priest_demands_a_price
    {P : Type}
    (caretaker : P)
    (ordained canBaptizeInNeed : P → Prop)
    (status : ¬ ordained caretaker)
    (need : canBaptizeInNeed caretaker) :
    ¬ (∀ p, canBaptizeInNeed p → ordained p) := Aquinas.Tertia.universal_availability_in_need_rules_out_an_absolute_ordained_minister_requirement P caretaker ordained canBaptizeInNeed status need

/-- II-II.100.2, ad 2. The pair of equal amounts yields a counterexample to a decision by amount. -/
theorem a_mass_stipend_and_a_price_of_consecration_cannot_be_distinguished_by_amount_alone (amount : Nat) :
    ¬ (∀ a b : Aquinas.SpiritualGoodsAndSale.Transfer, a.amount = amount → b.amount = amount →
        (Aquinas.SpiritualGoodsAndSale.treatsGraceAsSale a ↔ Aquinas.SpiritualGoodsAndSale.treatsGraceAsSale b)) := by
  obtain ⟨a, b, leftAmount, rightAmount, sale, support⟩ :=
    Aquinas.SpiritualGoodsAndSale.equal_payments_can_differ_as_price_and_maintenance amount
  exact fun h => support ((h a b leftAmount rightAmount).mp sale)

/-- II-II.100.2, ad 3. The reply assigns the excommunication-related payment to a prior fault. If the payment exhausts that distinct title it cannot be inferred to purchase the act of absolution. -/
theorem a_penalty_for_an_earlier_fault_and_a_price_for_absolution_have_different_grounds
    {T G : Type}
    (ground : T → G)
    (penaltyTitle priceOfAbsolution : G)
    (transfer : T)
    (priorFault : ground transfer = penaltyTitle)
    (distinctGrounds : penaltyTitle ≠ priceOfAbsolution) :
    ground transfer ≠ priceOfAbsolution := fun h => distinctGrounds (priorFault.symm.trans h)

/-- II-II.100.2, ad 4. Aquinas places a limit on customary permission by natural and divine law. A willingly given stipend under an approved custom has a different ground from a price exacted as a condition. -/
theorem custom_does_not_set_aside_the_prohibition_of_a_sacramental_price
    {T : Type}
    (customary price permitted : T → Prop)
    (exaction : T)
    (practice : customary exaction)
    (sale : price exaction)
    (higherRule : ∀ t, price t → ¬ permitted t) :
    customary exaction ∧ ¬ permitted exaction := ⟨practice, higherRule exaction sale⟩

/-- II-II.100.2, ad 5. The reply distinguishes obtaining a spiritual office from vindicating an existing right. A payment made at a stage before title is conferred cannot be justified on the latter ground. -/
theorem the_same_obstruction_has_different_significance_before_and_after_acquisition_of_title
    {S : Type}
    (holdsRight vindicatesRight : S → Prop)
    (beforeAward afterAward : S)
    (early : ¬ holdsRight beforeAward)
    (later : holdsRight afterAward)
    (existing : ∀ s, vindicatesRight s → holdsRight s) :
    (¬ vindicatesRight beforeAward) ∧ holdsRight afterAward := ⟨fun h => early (existing beforeAward h), later⟩

/-- II-II.100.2, ad 6. Aquinas refers forward in rejecting the claim that marriage gives no grace. The posthumous Supplement discusses this point in 42.3. Its argument from the grace needed for worthy exercise excludes the general denial, while leaving a distinct natural aspect of marriage. -/
theorem the_grace_for_the_marital_office_precludes_treating_marriage_as_merely_a_natural_office
    {P : Type}
    (spouse : P)
    (receivesMaritalTask gracedForTask suppliedForWorthyUse : P → Prop)
    (institution : receivesMaritalTask spouse)
    (divineGift : ∀ p, receivesMaritalTask p → suppliedForWorthyUse p)
    (need : ∀ p, suppliedForWorthyUse p → gracedForTask p) :
    ¬ (∀ p, receivesMaritalTask p → ¬ gracedForTask p) := fun denial => denial spouse institution (Aquinas.Supplement.the_gift_of_an_office_can_include_grace_for_its_worthy_exercise P spouse receivesMaritalTask gracedForTask suppliedForWorthyUse institution divineGift need)

end Aquinas.ThePriceOfGraceAndTheSupportOfAMinisterDisputed
