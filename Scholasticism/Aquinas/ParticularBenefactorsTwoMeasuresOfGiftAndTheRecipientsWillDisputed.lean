import Scholasticism.Aquinas.ContemptImpossibilityAndTheGravityOfARefusalDisputed
import Scholasticism.Aquinas.GratitudeAndBenefit

namespace Aquinas.ParticularBenefactorsTwoMeasuresOfGiftAndTheRecipientsWillDisputed

/-- II-II.106.1, arg. 1. The objection cites the greatest benefactors. To subsume all gratitude under religion or piety requires treating the cases of God and parents as exhausting the grounds for thanksgiving. -/
theorem being_indebted_to_god_and_parents_does_not_in_itself_exhaust_the_class_of_persons_to_whom_gratitude_is_due
    {P : Type}
    (owesGratitude religiousOrFilial : P → Prop)
    (privateBenefactor : P)
    (thanks : owesGratitude privateBenefactor)
    (otherTitle : ¬ religiousOrFilial privateBenefactor) :
    ¬ (∀ p, owesGratitude p → religiousOrFilial p) := fun h => otherTitle (h privateBenefactor thanks)

/-- II-II.106.1, arg. 2. The objection identifies a grateful return with proportionate repayment. Its conclusion also needs proportionality as a sufficient criterion of strict exchange. -/
theorem proportionate_return_is_a_species_of_commutative_justice_only_under_the_required_sense_of_debt
    {A : Type}
    (gratefulReturn proportionate commutative : A → Prop)
    (comparison : ∀ a, gratefulReturn a → proportionate a)
    (sufficient : ∀ a, proportionate a → commutative a) :
    ∀ a, gratefulReturn a → commutative a := fun a h => sufficient a (comparison a h)

/-- II-II.106.1, arg. 3. A grateful return may preserve friendship. That very act can still have a special formal ground connected with the benefit received, defeating a universal exclusion of distinct virtue from actions that preserve friendship. -/
theorem helping_sustain_friendship_does_not_exclude_a_specific_virtue_of_gratitude
    {A : Type}
    (preservesFriendship answersParticularGift : A → Prop)
    (returnGift : A)
    (friendship : preservesFriendship returnGift)
    (gift : answersParticularGift returnGift) :
    ¬ (∀ a, preservesFriendship a → ¬ answersParticularGift a) := fun h => h returnGift friendship gift

/-- II-II.106.1, s. c.. The contrary appeals to Cicero’s enumeration. The conclusion concerns the place of gratitude within that classification and presupposes the significance of its separate entry. -/
theorem ciceros_division_classifies_gratitude_as_a_special_part_of_justice
    {V : Type}
    (separatelyListed recognizedPart : V → Prop)
    (gratitude : V)
    (cicero : separatelyListed gratitude)
    (division : ∀ v, separatelyListed v → recognizedPart v) :
    recognizedPart gratitude := division gratitude cicero

/-- II-II.106.1, ad 1. Aquinas explicitly refers to his earlier inclusion of thanksgiving among the acts of religion. In the account of prayer, appeal to holiness and recollection of gifts each supply a ground for address. -/
theorem the_prior_analysis_of_prayer_identifies_previous_gifts_as_a_ground_for_thanking_god
    {A : Type}
    (appealsToHoliness recallsPastGifts suppliesGround : A → Prop)
    (appeal thanks : A)
    (sacred : appealsToHoliness appeal)
    (grateful : recallsPastGifts thanks)
    (divineGround : ∀ a, appealsToHoliness a → suppliesGround a)
    (receivedGround : ∀ a, recallsPastGifts a → suppliesGround a) :
    suppliesGround appeal ∧ suppliesGround thanks := Aquinas.PetitionAndPrayer.thanksgiving_and_obsecration_appeal_to_different_grounds appealsToHoliness recallsPastGifts suppliesGround appeal thanks sacred grateful divineGround receivedGround

/-- II-II.106.1, ad 2. The reply distinguishes an enforceable bargain from a moral debt of honesty. Two returns equal in amount can have different titles depending on whether a contractual obligation fixes them. -/
theorem equal_returns_can_be_made_under_a_binding_contract_or_spontaneously_as_a_debt_of_gratitude
    {T N : Type}
    (amount : T → N)
    (boundByContract : T → Prop)
    (repayment gift : T)
    (equalAmounts : amount repayment = amount gift)
    (legalDebt : boundByContract repayment)
    (spontaneous : ¬ boundByContract gift) :
    ¬ (∀ a b, amount a = amount b → (boundByContract a ↔ boundByContract b)) := fun h => spontaneous ((h repayment gift equalAmounts).mp legalDebt)

/-- II-II.106.1, ad 3. The reply treats friendship as encouraged by virtuous action in general. A grateful return can serve friendship through that more general relation as well as specifically answering the giver. -/
theorem a_particular_return_of_benefit_can_sustain_friendship_by_being_a_work_of_gratitude
    {A : Type}
    (actOfGratitude virtuous supportsFriendship : A → Prop)
    (returnGift : A)
    (gratitude : actOfGratitude returnGift)
    (particularVirtue : ∀ a, actOfGratitude a → virtuous a)
    (generalRule : ∀ a, virtuous a → supportsFriendship a) :
    actOfGratitude returnGift ∧ supportsFriendship returnGift := ⟨gratitude, generalRule returnGift (particularVirtue returnGift gratitude)⟩

/-- II-II.106.2, arg. 1. The objector argues from the absolute good of innocence. Its ranking of the debt is valid on the premise that the size of the gift is the relevant measure of gratitude. -/
theorem ranking_innocence_above_restored_justice_by_size_of_gift_determines_gratitude_only_on_that_measure
    {G : Type}
    (greaterGift greaterDebt : G → G → Prop)
    (innocence restoredJustice : G)
    (magnitude : greaterGift innocence restoredJustice)
    (measure : ∀ x y, greaterGift x y → greaterDebt x y) :
    greaterDebt innocence restoredJustice := measure innocence restoredJustice magnitude

/-- II-II.106.2, arg. 2. The objection cites Confessions 2. The claim that one who avoided a fault has no debt to mercy fails on Augustine’s premise that grace also accounts for preservation from the fault. -/
theorem augustines_comparison_credits_prevention_as_well_as_healing_to_divine_mercy
    {P : Type}
    (preserved owesMercy : P → Prop)
    (innocent : P)
    (preservation : preserved innocent)
    (augustine : ∀ p, preserved p → owesMercy p) :
    ¬ (∀ p, preserved p → ¬ owesMercy p) := fun h => h innocent preservation (augustine innocent preservation)

/-- II-II.106.2, arg. 3. The objector again invokes Augustine’s acknowledgment both of pardon and of evils avoided. Its special comparison uses uninterrupted duration of preservation as the measure. -/
theorem a_longer_continuity_of_grace_gives_the_objections_ranking_when_continuity_fixes_the_measure
    {G : Type}
    (longerContinuity greaterDebt : G → G → Prop)
    (preservation pardon : G)
    (uninterrupted : longerContinuity preservation pardon)
    (ruleOfDuration : ∀ g h, longerContinuity g h → greaterDebt g h) :
    greaterDebt preservation pardon := ruleOfDuration preservation pardon uninterrupted

/-- II-II.106.2, s. c.. The contrary reads Luke 7 about the love of one forgiven more. The answer distinguishes the absolute magnitude of a gift from its gratuity relative to someone who had deserved punishment. -/
theorem lukes_greater_forgiveness_gives_a_distinct_comparison_from_the_absolute_size_of_innocence
    {G : Type}
    (greaterAbsolutely moreGratuitousForRecipient : G → G → Prop)
    (preservation pardon : G)
    (magnitude : greaterAbsolutely preservation pardon)
    (gratuity : moreGratuitousForRecipient pardon preservation)
    (asymmetric : ∀ a c, moreGratuitousForRecipient a c → ¬ moreGratuitousForRecipient c a) :
    ¬ (∀ a c, greaterAbsolutely a c → moreGratuitousForRecipient a c) := Aquinas.GratitudeAndBenefit.magnitude_of_the_gift_and_gratuity_relative_to_the_recipient_can_rank_differently greaterAbsolutely moreGratuitousForRecipient preservation pardon magnitude gratuity asymmetric

/-- II-II.106.3, arg. 1. The objection invokes Sirach on conduct toward oneself. Applying the interpersonal debt to that case assumes away the difference between self-care and a benefit from one person to another. -/
theorem self_benefit_challenges_the_universal_claim_only_if_it_counts_as_a_benefit_between_distinct_persons
    {P : Type}
    (owesThanksTo : P → P → Prop)
    (selfActor : P)
    (interpersonal : ∀ p q, owesThanksTo p q → p ≠ q) :
    ¬ owesThanksTo selfActor selfActor := fun h => interpersonal selfActor selfActor h rfl

/-- II-II.106.3, arg. 2. The objection notices a defect in manner. To infer no gratitude at all it must treat that defect as excluding every remaining benefit. -/
theorem a_grudging_or_delayed_gift_would_erase_all_gratitude_only_if_every_defect_destroyed_its_entire_character_as_a_benefit
    {G : Type}
    (badlyGiven stillABenefit : G → Prop)
    (delayedGift : G)
    (delay : badlyGiven delayedGift)
    (residue : stillABenefit delayedGift) :
    ¬ (∀ g, badlyGiven g → ¬ stillABenefit g) := fun h => h delayedGift delay residue

/-- II-II.106.3, arg. 3. The objector says no one owes thanks for pursuit of the agent’s own benefit. A mixed intention challenges the assumption that self-advantage must be the sole aim. -/
theorem a_givers_own_advantage_excludes_gratitude_only_if_it_excludes_intention_to_benefit_the_recipient
    {A : Type}
    (aimsAtOwnGood aimsAtOthersGood : A → Prop)
    (sharedUndertaking : A)
    (own : aimsAtOwnGood sharedUndertaking)
    (other : aimsAtOthersGood sharedUndertaking) :
    ¬ (∀ a, aimsAtOwnGood a → ¬ aimsAtOthersGood a) := fun h => h sharedUndertaking own other

/-- II-II.106.3, arg. 4. The objector invokes the status of an enslaved person to deny any scope for gratitude. Its conclusion requires denying that such a person can do anything beyond what is already required. -/
theorem the_historical_objection_about_enslaved_service_assumes_every_act_is_due_under_the_existing_relation
    {A : Type}
    (performedByServant owedInRole : A → Prop)
    (generousService : A)
    (byServant : performedByServant generousService)
    (beyondDuty : ¬ owedInRole generousService) :
    ¬ (∀ a, performedByServant a → owedInRole a) := fun h => beyondDuty (h generousService byServant)

/-- II-II.106.3, arg. 5. The objector also considers a prosperous or morally changed benefactor. For poverty to exclude all gratitude, one needs the broad premise that grateful acknowledgment is impossible without an available material return. -/
theorem the_objection_about_poverty_requires_every_possible_return_to_be_a_material_repayment
    {P : Type}
    (canAcknowledge canPay : P → Prop)
    (poor : P)
    (gratitude : canAcknowledge poor)
    (poverty : ¬ canPay poor) :
    ¬ (∀ p, canAcknowledge p → canPay p) := fun h => poverty (h poor gratitude)

/-- II-II.106.3, arg. 6. The objection points to the case in which one proposed repayment would harm its recipient. Its premise excludes that particular return, leaving open whether another fitting return is available. -/
theorem a_harmful_return_would_be_forbidden_on_the_objections_own_principle_of_benefit
    {A : Type}
    (harmful fittingReturn : A → Prop)
    (proposed : A)
    (damage : harmful proposed)
    (condition : ∀ a, fittingReturn a → ¬ harmful a) :
    ¬ fittingReturn proposed := fun h => condition proposed h damage

/-- II-II.106.3, s. c.. The contrary cites 1 Thessalonians 5. Applied within the scope assigned to the injunction, a specific instance of receiving a benefit calls for thanksgiving. -/
theorem the_apostolic_injunction_in_first_thessalonians_extends_thanksgiving_across_circumstances
    {C : Type}
    (withinPrecept giveThanks : C → Prop)
    (circumstance : C)
    (scope : withinPrecept circumstance)
    (paulineRule : ∀ c, withinPrecept c → giveThanks c) :
    giveThanks circumstance := paulineRule circumstance scope

/-- II-II.106.3, ad 1. The reply preserves a metaphorical division of a person into parts. Under the literal interpersonal description giver and beneficiary must be distinct, so the self-directed case belongs elsewhere. -/
theorem senecas_interpersonal_sense_of_a_benefit_excludes_self_care_as_a_literal_gift_to_another
    {P : Type}
    (givesBenefitTo : P → P → Prop)
    (otherPerson : ∀ p q, givesBenefitTo p q → p ≠ q) :
    ∀ p, ¬ givesBenefitTo p p := fun p h => otherPerson p p h rfl

/-- II-II.106.3, ad 2. The numbers witness compatibility only and are not ascribed to Aquinas or Seneca. -/
theorem a_defect_in_the_time_or_manner_of_giving_can_reduce_the_measure_without_erasing_every_benefit : ∃ prompt delayed : Nat, 0 < delayed ∧ delayed < prompt :=
  ⟨2, 1, by decide, by decide⟩

/-- II-II.106.3, ad 3. Seneca distinguishes wanting one’s own good exclusively from including the recipient in one’s intention. On Aquinas’s reading, an actual benefit intended for both need not involve loss to the giver. -/
theorem a_benefit_intended_for_both_parties_can_call_for_gratitude_even_when_the_giver_also_gains
    {A : Type}
    (benefitsGiver regardsRecipient gratitudeFitting : A → Prop)
    (sharedGift : A)
    (mutualGood : benefitsGiver sharedGift ∧ regardsRecipient sharedGift)
    (beneficiaryGround : ∀ a, regardsRecipient a → gratitudeFitting a) :
    gratitudeFitting sharedGift ∧ benefitsGiver sharedGift := ⟨beneficiaryGround sharedGift mutualGood.2, mutualGood.1⟩

/-- II-II.106.3, ad 4. Seneca distinguishes required labor from conduct arising from a friend’s affection. Aquinas uses that distinction to affirm the obligation of gratitude toward the enslaved person who freely gives beyond the assigned debt. -/
theorem service_beyond_what_is_owed_can_be_a_gift_from_the_person_whom_the_objection_treats_as_an_enslaved_servant
    {A : Type}
    (byServant freelyBeyondDuty callsForThanks : A → Prop)
    (service : A)
    (agent : byServant service)
    (freelyGiven : freelyBeyondDuty service)
    (giftRule : ∀ a, freelyBeyondDuty a → callsForThanks a) :
    ∃ a, byServant a ∧ callsForThanks a := ⟨service, agent, giftRule service freelyGiven⟩

/-- II-II.106.3, ad 5. Aquinas invokes Seneca on the first installment of a return. A grateful reception can be possible in the absence of means for a material return, and acknowledgment need not require that the benefactor first become needy. -/
theorem a_poor_recipient_can_begin_to_return_a_benefit_by_gratefully_receiving_it
    {P : Type}
    (gratefulReception hasMaterialMeans beginsReturn : P → Prop)
    (poor : P)
    (gratitude : gratefulReception poor)
    (poverty : ¬ hasMaterialMeans poor)
    (firstReturn : ∀ p, gratefulReception p → beginsReturn p) :
    beginsReturn poor ∧ ¬ hasMaterialMeans poor := ⟨firstReturn poor gratitude, poverty⟩

/-- II-II.106.3, ad 6. The reply judges a return under the fitting purpose at the time it is made. It distinguishes the later harm that arises through the beneficiary’s own lack of care. -/
theorem a_recipients_later_misuse_is_distinct_from_the_reasonable_usefulness_of_the_return_at_the_time_of_giving
    {A : Type}
    (usefulWhenGiven laterMisused : A → Prop)
    (returnGift : A)
    (apt : usefulWhenGiven returnGift)
    (subsequent : laterMisused returnGift) :
    ¬ (∀ a, laterMisused a → ¬ usefulWhenGiven a) := fun h => h returnGift subsequent apt

end Aquinas.ParticularBenefactorsTwoMeasuresOfGiftAndTheRecipientsWillDisputed
