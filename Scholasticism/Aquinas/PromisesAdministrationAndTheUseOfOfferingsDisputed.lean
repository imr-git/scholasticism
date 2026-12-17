import Scholasticism.Aquinas.OfferingFirstFruitsAndTheObligationOfWorshipDisputed
import Scholasticism.Aquinas.OfferingsAndFirstFruits

namespace Aquinas.PromisesAdministrationAndTheUseOfOfferingsDisputed

/-- II-II.86.1, arg. 1. The objection adduces the three annual feasts. Cessation of that particular ceremonial obligation would exclude an obligation resting solely on its continuing force. -/
theorem exodus_establishes_a_ceremonial_ground_for_the_offering_at_the_three_feasts
    {A : Type}
    (boundSolelyByOldCeremony stillBinding : A → Prop)
    (feastOffering : A)
    (classification : boundSolelyByOldCeremony feastOffering)
    (cessation : ∀ a, boundSolelyByOldCeremony a → ¬ stillBinding a) :
    ¬ stillBinding feastOffering := cessation feastOffering classification

/-- II-II.86.1, arg. 2. The objection treats the gift as optional before offering and completed afterwards. The conclusion holds under that exhaustive division, which leaves no intermediate state. -/
theorem the_before_and_after_objection_has_no_place_for_a_pledge_awaiting_delivery
    {T : Type}
    (beforeVoluntaryChoice alreadyDelivered owedNow : T → Prop)
    (division : ∀ t, beforeVoluntaryChoice t ∨ alreadyDelivered t)
    (beforeRule : ∀ t, beforeVoluntaryChoice t → ¬ owedNow t)
    (afterRule : ∀ t, alreadyDelivered t → ¬ owedNow t) :
    ∀ t, ¬ owedNow t := fun t => (division t).elim (beforeRule t) (afterRule t)

/-- II-II.86.1, arg. 3. The objection cites a decree barring an exaction in exchange for communion. Excluding every pre-existing obligation would require treating every due gift as a charge for communion. -/
theorem the_synodal_prohibition_of_a_charge_for_communion_does_not_by_itself_address_every_antecedent_debt
    {G : Type}
    (preexistingDebt chargeForCommunion : G → Prop)
    (gift : G)
    (prior : preexistingDebt gift)
    (distinctGround : ¬ chargeForCommunion gift) :
    ¬ (∀ g, preexistingDebt g → chargeForCommunion g) := fun h => distinctGround (h gift prior)

/-- II-II.86.1, s. c.. The contrary cites Gregory’s exhortation that the faithful provide something. With its existential scope it supplies an offering for the person addressed. -/
theorem gregorys_exhortation_at_mass_requires_some_offering_without_naming_its_quantity
    {P G : Type}
    (amongFaithful : P → Prop)
    (shouldProvide : P → G → Prop)
    (person : P)
    (membership : amongFaithful person)
    (gregory : ∀ p, amongFaithful p → ∃ g, shouldProvide p g) :
    ∃ g, shouldProvide person g := gregory person membership

/-- II-II.86.1, ad 1. Aquinas replies that another cause can ground an offering under the new law. A prior agreement provides a case without the old festival obligation. -/
theorem ending_the_obligation_peculiar_to_an_ancient_feast_does_not_end_an_obligation_from_an_agreement
    {A : Type}
    (promised oldFestivalDuty owesOffering : A → Prop)
    (gift : A)
    (agreement : promised gift)
    (currentGround : ∀ a, promised a → owesOffering a)
    (differentLaw : ¬ oldFestivalDuty gift) :
    owesOffering gift ∧ ¬ oldFestivalDuty gift := ⟨currentGround gift agreement, differentLaw⟩

/-- II-II.86.1, ad 2. The reply distinguishes dedication or promise from handing over the thing. After the promise but before delivery an actual unpaid obligation can stand. -/
theorem a_gift_pledged_in_advance_can_still_be_due_for_actual_delivery
    {G : Type}
    (pledged delivered owesDelivery : G → Prop)
    (promisedGift : G)
    (promise : pledged promisedGift)
    (outstanding : ¬ delivered promisedGift)
    (binding : ∀ g, pledged g → (¬ delivered g) → owesDelivery g) :
    owesDelivery promisedGift ∧ ¬ delivered promisedGift := ⟨binding promisedGift promise outstanding, outstanding⟩

/-- II-II.86.1, ad 3. Aquinas allocates adjudication about a prior obligation to a superior distinct from the priest who would receive the offering. The formal reading distinguishes roles and grounds in his account. -/
theorem the_historical_reply_distinguishes_adjudicating_an_antecedent_duty_from_charging_for_a_sacrament
    {P : Type}
    (adjudicatesAntecedentDebt receivesOffering : P → Prop)
    (superior priest : P)
    (jurisdiction : adjudicatesAntecedentDebt superior)
    (interestedRole : receivesOffering priest)
    (offices : superior ≠ priest) :
    ∃ p q, adjudicatesAntecedentDebt p ∧ receivesOffering q ∧ p ≠ q := ⟨superior, priest, jurisdiction, interestedRole, offices⟩

/-- II-II.86.2, arg. 1. The objection adduces Hebrews on beneficence and sharing. A distribution to the poor supplies an instance of the wider sacrificial language. -/
theorem hebrews_uses_sacrificial_language_of_goods_shared_with_people_in_need
    {A : Type}
    (sharedWithPoor calledSacrifice : A → Prop)
    (gift : A)
    (beneficence : sharedWithPoor gift)
    (hebrews : ∀ a, sharedWithPoor a → calledSacrifice a) :
    ∃ a, sharedWithPoor a ∧ calledSacrifice a := ⟨gift, beneficence, hebrews gift beneficence⟩

/-- II-II.86.2, arg. 2. The objector points to monks receiving a share of offerings. A monk who receives without holding priestly office refutes exclusivity concerning eventual receipt. -/
theorem a_monk_receiving_parish_goods_would_defeat_an_exclusive_claim_about_all_beneficiaries
    {P : Type}
    (receivesShare priest : P → Prop)
    (monk : P)
    (distribution : receivesShare monk)
    (office : ¬ priest monk) :
    ¬ (∀ p, receivesShare p → priest p) := fun h => office (h monk distribution)

/-- II-II.86.2, arg. 3. The objection points to lay purchasers of offered goods. Such a purchase supports a conclusion about eventual use, distinct from original administrative responsibility. -/
theorem an_authorized_sale_to_a_layperson_can_transfer_the_use_of_a_material_good
    {P G : Type}
    (buysWithPermission mayUse : P → G → Prop)
    (buyer : P)
    (bread : G)
    (sale : buysWithPermission buyer bread)
    (transfer : ∀ p g, buysWithPermission p g → mayUse p g) :
    mayUse buyer bread := transfer buyer bread sale

/-- II-II.86.2, s. c.. The contrary cites the canon and its scriptural comparison with Aaron’s house. Its rule restricts use of the consecrated goods under its scope. -/
theorem the_canon_attributed_to_damasus_is_invoked_by_analogy_with_the_consecrated_bread
    {P G : Type}
    (admittedToPriestlyUse : P → Prop)
    (permittedUse : P → G → Prop)
    (layperson : P)
    (consecratedBread : G)
    (scope : ∀ p, permittedUse p consecratedBread → admittedToPriestlyUse p)
    (outsideOffice : ¬ admittedToPriestlyUse layperson) :
    ¬ permittedUse layperson consecratedBread := fun h => outsideOffice (scope layperson h)

/-- II-II.86.2, ad 1. The reply distinguishes almsgiving immediately to a poor person from an offering distributed through a minister. The assumption of different persons supplies the administrative distinction. -/
theorem the_poor_can_receive_the_benefit_of_a_proper_offering_through_a_ministers_distribution
    {P G : Type}
    (administers receivesSupport : P → G → Prop)
    (minister beneficiary : P)
    (gift : G)
    (office : administers minister gift)
    (distribution : receivesSupport beneficiary gift)
    (distinct : minister ≠ beneficiary) :
    ∃ p q g, administers p g ∧ receivesSupport q g ∧ p ≠ q := Aquinas.OfferingsAndFirstFruits.entrusted_offerings_can_be_administered_for_the_poor administers receivesSupport minister beneficiary gift office distribution distinct

/-- II-II.86.2, ad 2. Aquinas enumerates distribution to the poor, service at the altar and oversight of a parish. The ground of the monk’s receipt changes with the case. -/
theorem receipt_by_a_monk_can_be_grounded_in_need_or_in_an_office_connected_with_the_parish
    {P : Type}
    (poorRecipient altarMinister parishRector mayReceive : P → Prop)
    (charitable : ∀ p, poorRecipient p → mayReceive p)
    (voluntaryGifts : ∀ p, altarMinister p → mayReceive p)
    (administration : ∀ p, parishRector p → mayReceive p) :
    ∀ p, (poorRecipient p ∨ altarMinister p ∨ parishRector p) → mayReceive p := fun p h => h.elim (charitable p) (fun k => k.elim (voluntaryGifts p) (administration p))

/-- II-II.86.2, ad 3. The reply distinguishes unconsecrated goods authorized for transfer from consecrated vessels and vestments. The two can differ in permitted use despite both having been offered. -/
theorem permitted_transfer_of_unconsecrated_goods_does_not_extend_the_permission_to_consecrated_vessels
    {G : Type}
    (offered consecrated permittedLayUse : G → Prop)
    (vessel bread : G)
    (both : offered vessel ∧ offered bread)
    (dedication : consecrated vessel)
    (restriction : ∀ g, consecrated g → ¬ permittedLayUse g)
    (authorized : permittedLayUse bread) :
    (∃ g, offered g ∧ permittedLayUse g) ∧ (∃ g, offered g ∧ ¬ permittedLayUse g) := ⟨⟨bread, both.2, authorized⟩, ⟨vessel, both.1, restriction vessel dedication⟩⟩

end Aquinas.PromisesAdministrationAndTheUseOfOfferingsDisputed
