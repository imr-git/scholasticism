import Scholasticism.Aquinas.RestitutionPossessionAndRepairOfReputationDisputed
import Scholasticism.Aquinas.MoralJudicialLaw

namespace Aquinas.RestitutionJudicialPenaltyAndProspectiveGainDisputed

/-- II-II.62.3, arg. 1. Exodus 22 prescribes a multiple in the cited cases. The objection treats that sum as the debt of restitution itself. For any positive loss four times exceeds the loss. -/
theorem taking_the_multiple_in_exodus_as_the_amount_of_restitution_would_make_it_exceed_the_amount_originally_lost
    {A : Type}
    (loss : A → Nat)
    (caseInPoint : A)
    (positiveLoss : 0 < loss caseInPoint) :
    loss caseInPoint < 4 * loss caseInPoint := by omega

/-- II-II.62.3, arg. 2. The objection combines Romans 15 on instruction from Scripture with the offer in Luke 19 and gives every such example force as an obligation. -/
theorem taking_zacchaeuss_fourfold_offer_as_a_universal_obligation_requires_more_than_its_scriptural_record
    {A : Type}
    (recordedExample obligatory : A → Prop)
    (fourfoldOffer : A)
    (luke : recordedExample fourfoldOffer)
    (proposedReading : ∀ a, recordedExample a → obligatory a) :
    obligatory fourfoldOffer := proposedReading fourfoldOffer luke

/-- II-II.62.3, arg. 3. The objection infers an obligation from the judge’s ability to exact a sum beyond the loss. Its inference concerns the case after a just sentence. -/
theorem a_rightly_imposed_penalty_establishes_a_debt_after_sentence_under_the_objectors_principle
    {A : Type}
    (adjudgedPayable owedAfterJudgment : A → Prop)
    (additionalSum : A)
    (sentence : adjudgedPayable additionalSum)
    (enforceability : ∀ a, adjudgedPayable a → owedAfterJudgment a) :
    owedAfterJudgment additionalSum := enforceability additionalSum sentence

/-- II-II.62.3, s. c. Uniqueness determines the reparative portion of any restoring payment. -/
theorem the_payment_that_restores_a_fixed_shortfall_is_exactly_the_amount_lost
    (due held payment : Nat) (shortfall : held ≤ due)
    (balance : Aquinas.JusticeAndRight.MeetsDue due (held + payment)) :
    payment = due - held :=
  Aquinas.JusticeAndRestitution.repair_of_a_fixed_shortfall_determines_the_restitution_before_any_penalty
    due held payment shortfall balance

/-- II-II.62.3, ad 1. Aquinas reads Exodus as determining a judicial penalty and recalls his earlier result on the scope of the Old Law’s judicial precepts after Christ. -/
theorem reenactment_can_supply_a_new_legal_ground_for_a_penal_determination_with_mosaic_precedent
    {P : Type}
    (currentlyMosaic newlyEnacted currentlyBinding : P → Prop)
    (precept : P)
    (expiration : ¬ currentlyMosaic precept)
    (adoption : newlyEnacted precept)
    (forceOfLaw : ∀ p, newlyEnacted p → currentlyBinding p) :
    currentlyBinding precept ∧ ¬ currentlyMosaic precept := Aquinas.MoralJudicialLaw.particular_judicial_content_can_be_reenacted_under_new_authority currentlyMosaic newlyEnacted currentlyBinding precept expiration adoption forceOfLaw

/-- II-II.62.3, ad 2. Aquinas reads Zacchaeus’s offer as supererogatory. A same-unit calculation separates one restored loss from three additional units per unit lost. -/
theorem a_voluntary_fourfold_offer_can_include_a_gratuitous_surplus_above_restoration_of_one_loss
    {A : Type}
    (loss : A → Nat)
    (instanceGiven : A)
    (positiveLoss : 0 < loss instanceGiven) :
    4 * loss instanceGiven - loss instanceGiven = 3 * loss instanceGiven ∧ 0 < 3 * loss instanceGiven := by omega

/-- II-II.62.3, ad 3. Aquinas distinguishes the fixed original shortfall from a new penal debt grounded in the sentence. -/
theorem a_penalty_can_be_due_after_judgment_without_having_been_owed_before_it
    {T : Type}
    (owesPenalty : T → Prop)
    (beforeSentence afterSentence : T)
    (originalState : ¬ owesPenalty beforeSentence)
    (sentence : owesPenalty afterSentence) :
    owesPenalty afterSentence ∧ beforeSentence ≠ afterSentence := ⟨sentence, fun h => originalState (h ▸ sentence)⟩

/-- II-II.62.4, arg. 1. The objection considers destruction of seed and treats the full subsequent yield as the amount of present damage. -/
theorem counting_the_entire_future_crop_as_already_lost_requires_an_inference_from_seed_to_an_assured_harvest
    {C : Type}
    (sown assuredHarvest countsAsPresentLoss : C → Prop)
    (field : C)
    (sowing : sown field)
    (proposedCertainty : ∀ c, sown c → assuredHarvest c)
    (valuation : ∀ c, assuredHarvest c → countsAsPresentLoss c) :
    countsAsPresentLoss field := valuation field (proposedCertainty field sowing)

/-- II-II.62.4, arg. 2. The objection assumes that all gains possible on the creditor’s money should count as actual losses through late repayment. -/
theorem detaining_payment_and_the_loss_of_every_possible_profit_are_connected_only_if_the_relevant_gain_would_have_occurred
    {C : Type}
    (possibleGain assuredGain compensableAsActual : C → Prop)
    (investment : C)
    (prospect : possibleGain investment)
    (calculation : ∀ c, possibleGain c → assuredGain c)
    (valuation : ∀ c, assuredGain c → compensableAsActual c) :
    compensableAsActual investment := valuation investment (calculation investment prospect)

/-- II-II.62.4, arg. 3. The objector takes the servant’s words about reaping where one did not sow as a rule of divine justice and extrapolates to human recompense. -/
theorem the_objection_from_the_talents_transfers_a_reading_of_the_masters_speech_to_the_measure_of_human_restitution
    {R : Type}
    (attributedToDivineJustice humanRule : R → Prop)
    (largerReturn : R)
    (matthewReading : attributedToDivineJustice largerReturn)
    (proposedTransfer : ∀ r, attributedToDivineJustice r → humanRule r) :
    humanRule largerReturn := proposedTransfer largerReturn matthewReading

/-- II-II.62.4, s. c.. The contrary insists that compensation is just as restoring equality. A strict additional amount goes beyond a due amount already met. -/
theorem paying_for_an_unreceived_sum_as_well_as_the_whole_actual_loss_would_exceed_the_reparative_measure
    {A : Type}
    (actualLoss additional : A → Nat)
    (caseInPoint : A)
    (strictExtra : 0 < additional caseInPoint) :
    actualLoss caseInPoint < actualLoss caseInPoint + additional caseInPoint := by omega

/-- II-II.62.4, ad 1. The source gives one reply to the first two objections together. Both cases distinguish an opportunity from the actual acquisition of the hoped-for good. -/
theorem a_sown_field_and_money_available_for_investment_can_each_fail_to_produce_their_expected_return
    {S : Type}
    (prospect realized : S → Prop)
    (crop investment : S)
    (sown : prospect crop ∧ ¬ realized crop)
    (capital : prospect investment ∧ ¬ realized investment) :
    (prospect crop ∧ prospect investment) ∧ ¬ (∀ s, prospect s → realized s) := ⟨⟨sown.1, capital.1⟩, Aquinas.JusticeAndRestitution.an_uncertain_gain_need_not_have_the_value_of_actual_possession prospect realized investment capital.1 capital.2⟩

/-- II-II.62.4, ad 3. Aquinas offers two readings: the servant’s mistaken estimate or fruit of a gift due both to divine gift and human action. The model develops the second reading. -/
theorem a_fruit_of_a_gift_can_require_the_recipients_activity_while_presupposing_a_gift_the_recipient_did_not_originate
    {G F : Type}
    (divineGift : G → Prop)
    (fruitOf : F → G → Prop)
    (humanParticipation : F → Prop)
    (gift : G)
    (outcome : F)
    (origin : divineGift gift)
    (fruit : fruitOf outcome gift)
    (cooperation : humanParticipation outcome) :
    ∃ g f, divineGift g ∧ fruitOf f g ∧ humanParticipation f := ⟨gift, outcome, origin, fruit, cooperation⟩

end Aquinas.RestitutionJudicialPenaltyAndProspectiveGainDisputed
