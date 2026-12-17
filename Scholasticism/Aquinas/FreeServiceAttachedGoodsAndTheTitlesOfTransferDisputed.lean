import Scholasticism.Aquinas.ThePriceOfGraceAndTheSupportOfAMinisterDisputed

namespace Aquinas.FreeServiceAttachedGoodsAndTheTitlesOfTransferDisputed

/-- II-II.100.3, arg. 1. The objector cites gifts in 1 Samuel 9 and 1 Kings 14. The narrative detail of a gift cannot decide whether the giver bought the use of prophecy without a further premise about its purpose. -/
theorem a_gift_recorded_in_a_prophetic_narrative_is_evidence_of_purchase_only_if_it_was_a_price
    {G : Type}
    (offeredToProphet priceForProphecy : G → Prop)
    (gift : G)
    (narrative : offeredToProphet gift)
    (purposeAssumed : ∀ g, offeredToProphet g → priceForProphecy g) :
    priceForProphecy gift := purposeAssumed gift narrative

/-- II-II.100.3, arg. 2. The objection cites prayers for benefactors, support of preachers, and liturgical stipends. The Pauline support principle yields at least the coexistence of spiritual labor and temporal support. -/
theorem provision_for_a_preacher_is_enough_to_show_temporal_support_can_accompany_a_spiritual_act
    {P : Type}
    (preaches isSupported : P → Prop)
    (minister : P)
    (labor : preaches minister)
    (provision : ∀ p, preaches p → isSupported p) :
    ∃ p, preaches p ∧ isSupported p := ⟨minister, labor, provision minister labor⟩

/-- II-II.100.3, arg. 3. The objection extends professional payment for a teacher’s labor to an exercise of ecclesiastical power. A premise assimilating the two titles is needed for this conclusion. -/
theorem the_analogy_with_a_paid_teacher_requires_the_same_title_for_the_use_of_spiritual_office
    {A : Type}
    (payableLabor : A → Prop)
    (teaching exerciseOfOffice : A)
    (teacher : payableLabor teaching)
    (comparison : payableLabor teaching → payableLabor exerciseOfOffice) :
    payableLabor exerciseOfOffice := comparison teacher

/-- II-II.100.3, arg. 4. The objector cites requirements in some monasteries. The inference from admitting someone who contributes to selling admission identifies the purpose of every such contribution as obtaining a place. -/
theorem a_monetary_contribution_at_monastic_entry_is_a_price_only_if_obtaining_entry_is_its_ground
    {T : Type}
    (accompaniesEntry purchasesEntry : T → Prop)
    (fundsForFood : T)
    (entry : accompaniesEntry fundsForFood)
    (foodOnly : ¬ purchasesEntry fundsForFood) :
    ¬ (∀ t, accompaniesEntry t → purchasesEntry t) := fun h => foodOnly (h fundsForFood entry)

/-- II-II.100.3, s. c.. The contrary argues from the origin of the spiritual act to a rule excluding sale for gain. The rule concerning that origin remains a separate canonical premise. -/
theorem the_canonical_prohibition_applies_to_what_is_given_from_invisible_grace
    {A : Type}
    (proceedsFromGrace saleForProfitAllowed : A → Prop)
    (spiritualService : A)
    (source : proceedsFromGrace spiritualService)
    (canon : ∀ a, proceedsFromGrace a → ¬ saleForProfitAllowed a) :
    ¬ saleForProfitAllowed spiritualService := canon spiritualService source

/-- II-II.100.3, ad 1. Aquinas cites Jerome on Micah. A voluntary gift to sustain a prophet falls under a different title from an amount offered to purchase the exercise of prophecy. -/
theorem jeromes_interpretation_of_the_prophetic_gifts_assigns_them_a_maintenance_title
    {T G : Type}
    (ground : T → G)
    (support price : G)
    (offering : T)
    (receipt : ground offering = support)
    (distinction : support ≠ price) :
    ground offering ≠ price := fun h => distinction (receipt.symm.trans h)

/-- II-II.100.3, ad 2. Aquinas contrasts two rules for a funeral observance. A promise to donors remains compatible with service to someone who made no gift. The converse requirement would rule that very case out. -/
theorem promising_a_funeral_office_to_donors_and_withholding_it_from_all_nondonors_are_different_rules
    {P : Type}
    (gives receives : P → Prop)
    (giftless : P)
    (donorPromise : ∀ p, gives p → receives p)
    (unfunded : ¬ gives giftless)
    (served : receives giftless) :
    (∀ p, gives p → receives p) ∧ ¬ (∀ p, receives p → gives p) := ⟨donorPromise, fun h => unfunded (h giftless served)⟩

/-- II-II.100.3, ad 3. Aquinas distinguishes hiring labor from buying truth. A teacher already provided for by an office to instruct designated pupils cannot claim an additional fee from those pupils under the same title. -/
theorem remunerating_a_teachers_labor_and_charging_again_for_a_service_already_owed_have_different_titles
    {A : Type}
    (owedUnderOffice mayChargeAsNewLabor : A → Prop)
    (allottedLesson : A)
    (benefice : owedUnderOffice allottedLesson)
    (priorDuty : ∀ a, mayChargeAsNewLabor a → ¬ owedUnderOffice a) :
    ¬ mayChargeAsNewLabor allottedLesson := fun h => priorDuty allottedLesson h benefice

/-- II-II.100.3, ad 4. Aquinas separates admission from continuing support. A contribution for a needy community’s upkeep does not buy admission when the entrance is freely granted and there is no bargain for the place. -/
theorem free_admission_to_a_poor_monastery_can_be_distinguished_from_support_for_the_new_members_food
    {T : Type}
    (supportsFood bargainForEntry : T → Prop)
    (contribution : T)
    (upkeep : supportsFood contribution)
    (freelyAdmitted : ¬ bargainForEntry contribution) :
    ¬ (∀ t, supportsFood t → bargainForEntry t) := fun h => freelyAdmitted (h contribution upkeep)

/-- II-II.100.4, arg. 1. The objection takes every temporal good to be ordered to a spiritual end. Under that understanding an unqualified prohibition would also exclude ordinary temporal goods. -/
theorem an_indiscriminate_ban_on_selling_anything_ordered_to_a_spiritual_end_would_exclude_every_temporal_sale
    {G : Type}
    (temporal orderedToSpiritual saleAllowed : G → Prop)
    (teleology : ∀ g, temporal g → orderedToSpiritual g)
    (unrestrictedBan : ∀ g, orderedToSpiritual g → ¬ saleAllowed g) :
    ∀ g, temporal g → ¬ saleAllowed g := fun g h => unrestrictedBan g (teleology g h)

/-- II-II.100.4, arg. 2. The objection draws on Ambrose’s account of providing for captives. Its strength is to challenge a prohibition extending to every description under which a thing connected with worship may be transferred. -/
theorem ambroses_case_of_a_vessel_in_a_work_of_mercy_questions_the_scope_of_the_ban
    {G : Type}
    (connectedWithWorship saleUnderSomeDescription : G → Prop)
    (vessel : G)
    (connection : connectedWithWorship vessel)
    (ambrose : saleUnderSomeDescription vessel) :
    ¬ (∀ g, connectedWithWorship g → ¬ saleUnderSomeDescription g) := fun h => h vessel connection ambrose

/-- II-II.100.4, arg. 3. The Genesis narrative specifies a destination for land. To make it a precedent for the buying of a spiritual title requires a separate classification of what Abraham acquired. -/
theorem abrahams_purchase_of_land_for_burial_does_not_alone_show_that_a_sacred_right_was_purchased
    {T : Type}
    (forBurial purchaseOfSacredRight : T → Prop)
    (field : T)
    (genesis : forBurial field)
    (ordinaryLand : ¬ purchaseOfSacredRight field) :
    ¬ (∀ t, forBurial t → purchaseOfSacredRight t) := fun h => ordinaryLand (h field genesis)

/-- II-II.100.4, s. c.. The contrary quotes Pope Paschal on the inseparability of goods. Under the stated conditions one cannot sell the dependent benefit while leaving its spiritual basis outside the sale. -/
theorem paschals_rule_of_inseparability_applies_when_the_attachment_cannot_be_transferred_apart_from_the_office
    {T : Type}
    (transfersBenefit subjectsOffice : T → Prop)
    (transaction : T)
    (sold : transfersBenefit transaction)
    (inseparable : ∀ t, transfersBenefit t → subjectsOffice t) :
    ¬ (transfersBenefit transaction ∧ ¬ subjectsOffice transaction) := fun h => h.2 (inseparable transaction sold)

/-- II-II.100.4, ad 1. The reply permits sale under the temporal description and disallows attaching a price to the relation to the spiritual end. The two descriptions therefore cannot be identified under this judgment. -/
theorem a_temporal_good_and_its_order_to_a_spiritual_end_need_not_be_sold_under_the_same_description
    {D : Type}
    (saleAllowed : D → Prop)
    (temporal spiritualRelation : D)
    (temporalTitle : saleAllowed temporal)
    (limit : ¬ saleAllowed spiritualRelation) :
    temporal ≠ spiritualRelation := fun h => limit (h ▸ temporalTitle)

/-- II-II.100.4, ad 2. The answer distinguishes the material from the consecrated vessel. A new vessel formed of the same material requires its own consecration on Aquinas’s account. -/
theorem continuity_of_the_material_does_not_by_itself_carry_the_consecration_of_a_vessel
    {V M : Type}
    (material : V → M)
    (alreadyConsecrated : V → Prop)
    (prior newVessel : V)
    (sameMetal : material prior = material newVessel)
    (initial : alreadyConsecrated prior)
    (requiresConsecration : ¬ alreadyConsecrated newVessel) :
    ¬ (∀ a c, material a = material c → (alreadyConsecrated a ↔ alreadyConsecrated c)) := fun h => requiresConsecration ((h prior newVessel sameMetal).mp initial)

/-- II-II.100.4, ad 3. In a reply that also discusses Abraham, Jacob, patronage, and benefices, Aquinas expressly refers back to the distinction between the spiritual title to receive tithes and the temporal things distributed from them. -/
theorem a_lay_recipient_of_tithe_proceeds_need_not_acquire_the_spiritual_right_to_tithes
    {P : Type}
    (grantedProceeds canReceive hasTitheTitle : P → Prop)
    (beneficiary : P)
    (grant : grantedProceeds beneficiary)
    (distribution : ∀ p, grantedProceeds p → canReceive p)
    (reserved : ¬ hasTitheTitle beneficiary) :
    ¬ (∀ p, canReceive p → hasTitheTitle p) := by
  obtain ⟨p, proceeds, noTitle⟩ := Aquinas.SharedPastureAndTheTitlesOfEcclesiasticalGoodsDisputed.a_delegated_collection_or_transfer_of_proceeds_need_not_transfer_the_underlying_spiritual_title grantedProceeds canReceive hasTitheTitle beneficiary grant distribution reserved
  exact fun h => noTitle (h p proceeds)

end Aquinas.FreeServiceAttachedGoodsAndTheTitlesOfTransferDisputed
