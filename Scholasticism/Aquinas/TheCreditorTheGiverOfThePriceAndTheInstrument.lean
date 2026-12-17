import Scholasticism.Aquinas.HowMeritSatisfactionAndSacrificeArePredicated

namespace Aquinas.TheCreditorTheGiverOfThePriceAndTheInstrument

/-- III.48.4, arg. 1. The first objection takes belonging to the Lord in Psalm 23 as uninterrupted and regards repurchase as requiring loss of this very relation. The reply distinguishes authority and charitable union. -/
theorem if_redemption_required_losing_all_divine_ownership_the_psalms_claim_of_continued_ownership_would_exclude_it
    {P : Type}
    (person : P)
    (alwaysGoverned redeemed : P → Prop)
    (psalm : alwaysGoverned person)
    (repurchase : ∀ p, redeemed p → ¬ alwaysGoverned p) :
    ¬ redeemed person := fun h => repurchase _ h psalm

/-- III.48.4, ad 1. Lombard III.20 shows that captive and captor remain under divine governance. Aquinas distinguishes that relation from belonging by union of charity, invoking Daniel 4 and Romans 8. The continued governance of a captive lacking charity thus cannot refute the loss and restoration at issue. -/
theorem continuing_divine_governance_and_a_lost_union_of_charity_are_compatible_in_the_same_person
    {P : Type}
    (human captor : P)
    (lives governed captive inCharity : P → Prop)
    (humanLife : lives human)
    (captorLife : lives captor)
    (dependence : ∀ p, lives p → governed p)
    (bondage : captive human)
    (estrangement : ¬ inCharity human) :
    (governed human ∧ governed captor) ∧ ¬ (∀ p, governed p → inCharity p) := by
  have master := Lombard.the_captive_and_captor_depend_on_one_giver_of_life_even_during_the_permitted_captivity human captor lives governed captive humanLife captorLife dependence bondage
  exact ⟨master.1,fun all => estrangement (all _ master.1.1)⟩

/-- III.48.4, arg. 2. The objection cites Augustine on victory by justice and the rule against gaining a right by fraud. Under that rule the captor’s fraudulent seizure supplies no title to the price. The conclusion does not settle to whom satisfaction is due. -/
theorem fraudulent_acquisition_cannot_supply_the_title_needed_for_a_payment_owed_to_a_captor
    {P : Type}
    (captor : P)
    (usurps hasTitle owedPrice : P → Prop)
    (fraud : usurps captor)
    (noRight : ∀ p, usurps p → ¬ hasTitle p)
    (debt : ∀ p, owedPrice p → hasTitle p) :
    ¬ hasTitle captor ∧ ¬ owedPrice captor := by
  have lacks := noRight _ fraud
  exact ⟨lacks,fun h => lacks (debt _ h)⟩

/-- III.48.4, ad 2. Aquinas separates culpable adherence to the tempter, the divine judgment, and the captor acting without title. The distinction in III.46.3 excludes payment owed to the captor even when divine permission and a debt to the judge are affirmed. The offices of judge and subordinate minister explain the difference. -/
theorem permission_of_the_captivity_can_require_a_reckoning_to_the_judge_without_conceding_a_title_to_the_captor
    {C : Type}
    (c : C)
    (deserved permitted wrongs title owedCaptor owedJudge : C → Prop)
    (fault : deserved c)
    (government : ∀ x, deserved x → permitted x)
    (fraud : wrongs c)
    (proper : ∀ x, title x → ¬ wrongs x)
    (creditor : ∀ x, owedCaptor x → title x)
    (judgment : ∀ x, deserved x → owedJudge x) :
    owedJudge c ∧ permitted c ∧ ¬ owedCaptor c := by
  have earlier := Aquinas.TheGoodsOfThePassionAndTheSenseOfFigures.divine_permission_and_the_absence_of_a_captors_title_allow_satisfaction_without_payment_owed_to_the_captor c deserved permitted wrongs title owedCaptor fault government fraud proper creditor
  exact ⟨judgment _ fault,earlier.1,earlier.2.2⟩

/-- III.48.4, arg. 3. The objection assumes the possessor of a captive must be the recipient of the price in every redemption. Under that assumption the denial of payment to the devil excludes redemption. The reply distinguishes possession from creditor status. -/
theorem the_claim_that_every_price_goes_to_the_holder_would_make_payment_to_the_captor_necessary
    {P : Type}
    (captive captor : P)
    (heldBy paysTo : P → P → Prop)
    (redeemed : P → Prop)
    (bondage : heldBy captive captor)
    (noPayment : ¬ paysTo captive captor)
    (identity : ∀ a b, heldBy a b → redeemed a → paysTo a b) :
    ¬ redeemed captive := fun h => noPayment (identity _ _ bondage h)

/-- III.48.4, ad 3. Aquinas reassigns the recipient of the price according to the obligation that needs discharging. Given God as the one to whom it is due and the captor’s distinct role, a price offered to its proper recipient is not a claim in favor of the captor. -/
theorem paying_the_creditor_and_being_held_by_another_distinguish_recipient_from_captor
    {P : Type}
    (god captor : P)
    (receivesPrice creditor holds : P → Prop)
    (due : creditor god)
    (offering : receivesPrice god)
    (custody : holds captor)
    (exclusive : ∀ p, receivesPrice p → creditor p)
    (noTitle : ¬ creditor captor) :
    (creditor god ∧ receivesPrice god) ∧ (holds captor ∧ ¬ receivesPrice captor) := ⟨⟨due,offering⟩,custody,fun h => noTitle (exclusive _ h)⟩

/-- III.48.4, s. c.. First Peter 1 contrasts perishable silver and gold with Christ’s precious blood. Galatians 3 connects release from the law’s curse with what Christ bore. Under this scriptural use a redemptive price need not be money. -/
theorem first_peter_and_galatians_locate_the_price_in_the_passion_without_requiring_a_monetary_medium
    {G : Type}
    (offering : G)
    (dischargesDebt price monetary : G → Prop)
    (peter : ¬ monetary offering)
    (galatians : dischargesDebt offering)
    (function : ∀ g, dischargesDebt g → price g) :
    (price offering ∧ ¬ monetary offering) ∧ ¬ (∀ g, price g → monetary g) := by
  have paid := function _ galatians
  exact ⟨⟨paid,peter⟩,fun all => peter (all _ paid)⟩

/-- III.48.5, arg. 1. The Psalm addresses the God of truth as redeemer. If redemption under this description is ascribed wherever the shared divine title applies, the attribution reaches the Father as well as the Son. The article distinguishes this principal attribution from immediate payment. -/
theorem a_common_divine_title_can_support_redemption_ascribed_to_the_trinity_under_that_description
    {P : Type}
    (father son : P)
    (calledGodOfTruth redeemsPrincipally : P → Prop)
    (title : calledGodOfTruth father ∧ calledGodOfTruth son)
    (psalm : ∀ p, calledGodOfTruth p → redeemsPrincipally p) :
    redeemsPrincipally father ∧ redeemsPrincipally son := ⟨psalm _ title.1,psalm _ title.2⟩

/-- III.48.5, ad 1. Aquinas’s wording matches Lombard’s Magna glossatura on Psalm 30:6. The God of truth redeems in Christ, who voices the prayer committing his spirit. Distinguishing addressed person and incarnate speaker permits two grounded attributions, principal and immediate, in one event. -/
theorem the_gloss_on_the_god_of_truth_joins_the_one_addressed_with_the_one_in_whose_voice_the_prayer_is_heard
    {P E : Type}
    (father christ : P)
    (event : E)
    (principal immediate : P → E → Prop)
    (address : principal father event)
    (voice : immediate christ event)
    (persons : father ≠ christ) :
    (∃ e, principal father e ∧ immediate christ e) ∧ ¬ (∀ p q e, principal p e → immediate q e → p = q) := ⟨⟨event,address,voice⟩,fun all => persons (all _ _ _ address voice)⟩

/-- III.48.5, arg. 2. The objection invokes the gloss on Psalm 110:9 identifying the redemption sent with Christ, giver of release to captives. If the Father furnishes what serves as price, he can be called a giver under that broad description. The immediacy of giving remains to be determined. -/
theorem calling_the_one_who_gives_the_son_a_giver_of_the_price_does_not_specify_the_mode_of_giving
    {P G : Type}
    (father : P)
    (gift : G)
    (furnishes : P → G → Prop)
    (isPrice : G → Prop)
    (psalm : furnishes father gift)
    (gloss : isPrice gift) :
    ∃ g, furnishes father g ∧ isPrice g := ⟨gift,psalm,gloss⟩

/-- III.48.5, ad 2. The reply distinguishes paying immediately from commanding as primordial author. The article’s prior result gives an empowered giver of the price. Adding the distinction of Father and Son prevents an inference from the shared description of giving to personal identity. -/
theorem the_mandate_of_the_father_can_be_the_source_of_the_payment_made_immediately_by_christ
    {E : Type}
    (christ father price : E)
    (gives empowers : E → E → Prop)
    (payment : gives christ price)
    (commission : empowers father christ)
    (persons : christ ≠ father) :
    (∃ p, empowers father p ∧ gives p price) ∧ christ ≠ father := ⟨Aquinas.Tertia.the_immediate_giver_of_the_price_is_distinct_from_the_principal_source E christ father price gives empowers payment commission,persons⟩

/-- III.48.5, arg. 3. The objection takes Colossians 1:24 as affirming a benefit flowing from Paul’s suffering. Treating beneficial suffering as a sufficient condition of redemption would extend the title to Paul. Aquinas’s reply denies that general condition. -/
theorem pauls_suffering_for_the_church_would_count_as_redemptive_only_if_every_beneficial_suffering_did
    {E : Type}
    (paul : E)
    (benefits redeems : E → Prop)
    (colossians : benefits paul)
    (extension : ∀ e, benefits e → redeems e) :
    redeems paul := extension _ colossians

/-- III.48.5, ad 3. Lombard I.48 c.4 expressly contrasts the martyr’s benefit with Christ’s unique redeeming work. Aquinas identifies instruction and example, citing 2 Corinthians 1. Paul’s genuinely beneficial affliction supplies a counterexample to making every ecclesial benefit redemptive. -/
theorem pauls_exhortation_can_benefit_the_church_without_having_the_redeeming_efficacy_of_christs_act
    {E : Type}
    (paul christ : E)
    (benefits redeems : E → Prop)
    (exhortation : benefits paul)
    (distinct : paul ≠ christ)
    (proper : ∀ e, redeems e → e = christ) :
    (benefits paul ∧ ¬ redeems paul) ∧ ¬ (∀ e, benefits e → redeems e) := by
  have master := Lombard.a_martyrs_suffering_can_benefit_others_without_redeeming_them paul christ benefits redeems exhortation distinct proper
  exact ⟨master,fun all => master.2 (all _ master.1)⟩

/-- III.48.5, s. c.. Galatians identifies Christ as the one who redeems by bearing the curse. Under the stated uniqueness of bearing it, whoever redeems in this particular mode must be Christ. The restriction to the specified mode distinguishes this from the broad divine designation. -/
theorem the_uniqueness_of_the_one_who_bore_the_curse_is_relevant_to_the_immediate_title_in_galatians
    {P : Type}
    (christ : P)
    (bearsCurse redeemsThus : P → Prop)
    (galatians : ∀ p, redeemsThus p → bearsCurse p)
    (unique : ∀ p, bearsCurse p → p = christ) :
    ∀ p, redeemsThus p → p = christ := fun p h => unique p (galatians p h)

/-- III.48.6, arg. 1. The objection contrasts divine power in Isaiah with the weakness in 2 Corinthians 13. If all efficient saving action required a power absent wherever weakness occurs, the Passion could not have that role. The reply qualifies the respects of weakness and power. -/
theorem taking_weakness_in_the_assumed_flesh_as_absence_of_all_power_would_block_an_efficient_role
    {E : Type}
    (passion : E)
    (weak powerful efficacious : E → Prop)
    (paul : weak passion)
    (contrast : ∀ e, weak e → ¬ powerful e)
    (efficient : ∀ e, efficacious e → powerful e) :
    ¬ efficacious passion := fun h => contrast _ paul (efficient _ h)

/-- III.48.6, ad 1. The reply joins weakness in the flesh with received divine efficacy. III.43.2 had distinguished the humanity as instrument from the principal divine power in treating miracles. The general distinction explains why the instrumental effect does not displace either the divine source or the admitted human weakness. -/
theorem power_derived_from_the_principal_can_belong_to_a_weak_human_instrument
    {E : Type}
    (humanAct divinePower salvation : E)
    (instrumentOf produces : E → E → Prop)
    (weak : E → Prop)
    (union : instrumentOf humanAct divinePower)
    (power : produces divinePower salvation)
    (instrument : ∀ x y z, instrumentOf x y → produces y z → produces x z)
    (frailty : weak humanAct) :
    (produces humanAct salvation ∧ produces divinePower salvation) ∧ weak humanAct := ⟨Aquinas.Tertia.instrumental_human_action_does_not_displace_the_principal_divine_cause E humanAct divinePower salvation instrumentOf produces union power instrument,frailty⟩

/-- III.48.6, arg. 2. The objection generalizes from bodily contact, as in the healing by touch. Where such contact is absent, the purported universal condition would rule out the distant beneficiary. The reply distinguishes the contact appropriate to a spiritual effect. -/
theorem requiring_spatial_contact_for_every_recipient_would_exclude_the_distant_recipient
    {P : Type}
    (distant : P)
    (spatialContact reached : P → Prop)
    (distance : ¬ spatialContact distant)
    (physical : ∀ p, reached p → spatialContact p) :
    ¬ reached distant := fun h => distance (physical _ h)

/-- III.48.6, ad 2. Aquinas invokes Romans 3 and distinguishes spatial from spiritual contact. Given the spiritual communication through faith and its sacraments and the proposed efficacy of this contact, absence of physical proximity does not exclude a beneficiary. -/
theorem faith_and_the_sacraments_are_the_contact_named_for_receiving_a_spiritual_effect_at_a_distance
    {P : Type}
    (distant : P)
    (throughFaith spiritualContact spatialContact receives : P → Prop)
    (participation : throughFaith distant)
    (access : ∀ p, throughFaith p → spiritualContact p)
    (efficacy : ∀ p, spiritualContact p → receives p)
    (distance : ¬ spatialContact distant) :
    (spiritualContact distant ∧ receives distant) ∧ ¬ (∀ p, receives p → spatialContact p) := by
  have contact := access _ participation
  have effect := efficacy _ contact
  exact ⟨⟨contact,effect⟩,fun all => distance (all _ effect)⟩

/-- III.48.6, arg. 3. The objection contrasts meriting a result from another with efficiently producing it. If those predicates excluded each other as descriptions of an event under every respect, established merit would exclude efficiency. The reply distinguishes the human will and divine causality. -/
theorem receiving_a_reward_from_another_would_exclude_efficiency_only_if_one_respect_exhausted_the_causal_account
    {E : Type}
    (passion : E)
    (merits effects : E → Prop)
    (merit : merits passion)
    (exclusive : ∀ e, merits e → ¬ effects e) :
    ¬ effects passion := exclusive _ merit

/-- III.48.6, ad 3. Aquinas names five causal accounts: efficiency through divinity, merit referred to Christ’s will, satisfaction in release from penal debt, redemption in release from bondage, and sacrifice in reconciliation. The formal example distinguishes the first two and refutes an exclusivity asserted at the level of the undifferentiated event. -/
theorem a_single_event_can_be_meritorious_by_the_will_and_efficient_by_its_divine_source_under_different_respects
    {E R : Type}
    (passion : E)
    (will divineSource : R)
    (meritsUnder effectsUnder : E → R → Prop)
    (merit : meritsUnder passion will)
    (effect : effectsUnder passion divineSource)
    (different : will ≠ divineSource) :
    (∃ e r s, meritsUnder e r ∧ effectsUnder e s ∧ r ≠ s) ∧ ¬ (∀ e r s, meritsUnder e r → ¬ effectsUnder e s) := ⟨⟨passion,will,divineSource,merit,effect,different⟩,fun exclude => exclude _ _ _ merit effect⟩

/-- III.48.6, s. c.. First Corinthians 1:18 calls the word of the cross the power of God for those being saved. With the theological premise that divine power operates efficiently in salvation, this supplies the efficient description Aquinas seeks. -/
theorem pauls_word_of_the_cross_as_divine_power_supplies_an_efficient_cause_under_the_teaching_about_divine_power
    {E : Type}
    (cross : E)
    (exercisesDivinePower effectiveForSalvation : E → Prop)
    (paul : exercisesDivinePower cross)
    (efficient : ∀ e, exercisesDivinePower e → effectiveForSalvation e) :
    effectiveForSalvation cross := efficient _ paul

end Aquinas.TheCreditorTheGiverOfThePriceAndTheInstrument
