import Scholasticism.Aquinas.GiftsInstructionAndTheCausalPowersOfThingsDisputed

namespace Aquinas.WarrantForAReportedSignAndTheMeaningOfWordsDisputed

/-- II-II.96.3, arg. 1. The objector compares a supposed sign of fortune with an observed sign of an underlying bodily condition. One warranted example establishes no necessary connection for arbitrary other signs. -/
theorem a_natural_sign_preceding_one_kind_of_event_cannot_by_analogy_warrant_every_omen
    {S : Type}
    (precedesEvent groundedSign : S → Prop)
    (naturalSign omen : S)
    (natural : precedesEvent naturalSign ∧ groundedSign naturalSign)
    (earlier : precedesEvent omen)
    (lacksGround : ¬ groundedSign omen) :
    groundedSign naturalSign ∧ ¬ (∀ s, precedesEvent s → groundedSign s) := ⟨natural.2, fun h => lacksGround (h omen earlier)⟩

/-- II-II.96.3, arg. 2. The objection argues from widespread reported experience. The prior distinction between a customary sign and an authorized omen specifies the missing warrant. -/
theorem a_customary_expectation_is_not_sufficient_authority_for_the_meaning_assigned_to_a_sign
    {S : Type}
    (customary divinelyGiven dulyInstitutedOmen : S → Prop)
    (day : S)
    (custom : customary day)
    (absence : ¬ divinelyGiven day)
    (condition : ∀ s, dulyInstitutedOmen s → divinelyGiven s) :
    ¬ (∀ s, customary s → dulyInstitutedOmen s) := Aquinas.ObservanceAndCausalGrounds.a_lucky_day_claim_needs_a_ground_for_its_alleged_signification customary divinelyGiven dulyInstitutedOmen day custom absence condition

/-- II-II.96.3, arg. 3. The objection reads 1 Corinthians 10 on events that prefigure later realities. It needs an extra universal rule if an ordered succession of any two events is to count as prophetic signification. -/
theorem the_pauline_example_of_a_providential_type_does_not_turn_all_earlier_events_into_types
    {E : Type}
    (underProvidence propheticFigure : E → Prop)
    (ordinaryEvent : E)
    (orderOfEvents : underProvidence ordinaryEvent)
    (ordinary : ¬ propheticFigure ordinaryEvent) :
    ¬ (∀ e, underProvidence e → propheticFigure e) := fun h => ordinary (h ordinaryEvent orderOfEvents)

/-- II-II.96.3, s. c.. Augustine describes anxiety over a supposed prediction when a garment has already been damaged. The observed damage does not by itself provide evidence of another future loss. -/
theorem augustines_example_of_the_damaged_garment_distinguishes_observed_loss_from_future_misfortune
    {E : Type}
    (presentlyObserved evidenceOfFutureLoss : E → Prop)
    (garmentDamage : E)
    (damage : presentlyObserved garmentDamage)
    (lacksConnection : ¬ evidenceOfFutureLoss garmentDamage) :
    ¬ (∀ e, presentlyObserved e → evidenceOfFutureLoss e) := fun h => lacksConnection (h garmentDamage damage)

/-- II-II.96.3, ad 1. The reply distinguishes a feature linked to an underlying cause from an occurrence lacking that connection. Its general point can be expressed without any clinical inference. -/
theorem a_common_cause_can_explain_why_a_present_sign_bears_on_a_later_event
    {C S E : Type}
    (producesSign : C → S → Prop)
    (alsoTendsTo : C → E → Prop)
    (sign : S)
    (outcome : E)
    (commonCause : C)
    (presentEffect : producesSign commonCause sign)
    (laterTendency : alsoTendsTo commonCause outcome) :
    ∃ c, producesSign c sign ∧ alsoTendsTo c outcome := ⟨commonCause, presentEffect, laterTendency⟩

/-- II-II.96.3, ad 2. The earlier three successful trials and fourth failure bound the inference. -/
theorem a_few_apparent_omens_coming_true_are_insufficient_for_a_universal_rule_of_fortune :
    Aquinas.QuestionsCoincidencesAndLimitsOfInferenceDisputed.finiteForecastMatches 0 ∧
      ¬ (∀ trial, Aquinas.QuestionsCoincidencesAndLimitsOfInferenceDisputed.finiteForecastMatches trial) := by
  have evidence := Aquinas.QuestionsCoincidencesAndLimitsOfInferenceDisputed.several_successful_predictions_do_not_entail_accuracy_in_every_case
  exact ⟨evidence.1, evidence.2.2.2⟩

/-- II-II.96.3, ad 3. Aquinas attributes particular prophetic significance to the acts interpreted in the Pauline passage. The claim distinguishes a divinely given sign from the broader doctrine of providence. -/
theorem a_providential_event_can_be_a_scriptural_type_without_every_providential_event_being_prophetic
    {E : Type}
    (underProvidence divinelyGivenAsSign : E → Prop)
    (scripturalFigure ordinaryEvent : E)
    (typology : underProvidence scripturalFigure ∧ divinelyGivenAsSign scripturalFigure)
    (universalCare : underProvidence ordinaryEvent)
    (noSign : ¬ divinelyGivenAsSign ordinaryEvent) :
    (∃ e, underProvidence e ∧ divinelyGivenAsSign e) ∧ ¬ (∀ e, underProvidence e → divinelyGivenAsSign e) := ⟨⟨scripturalFigure, typology⟩, fun h => noSign (h ordinaryEvent universalCare)⟩

/-- II-II.96.4, arg. 1. The objection reasons from invocations spoken in reverence to writing and wearing the words. Even when the wording is preserved, the inference requires the assigned use to preserve the same ground of trust. -/
theorem the_same_words_spoken_and_written_need_not_support_every_claim_about_the_use_of_the_written_object
    {A W : Type}
    (wording : A → W)
    (trustsMaterialForm : A → Prop)
    (spoken written : A)
    (text : wording spoken = wording written)
    (first : ¬ trustsMaterialForm spoken)
    (second : trustsMaterialForm written) :
    wording spoken = wording written ∧ spoken ≠ written := ⟨text, fun h => first (h ▸ second)⟩

/-- II-II.96.4, arg. 2. The objection invokes the Psalm’s comparison with the deaf asp to support an inference across different cases. A simile can be textually apt without endorsing an attributed power. -/
theorem using_the_asp_as_a_scriptural_simile_does_not_decide_the_efficacy_of_a_human_practice
    {S : Type}
    (useAsSimile endorsesAttributedPower : S → Prop)
    (aspImage : S)
    (psalm : useAsSimile aspImage)
    (noEndorsement : ¬ endorsesAttributedPower aspImage) :
    ¬ (∀ s, useAsSimile s → endorsesAttributedPower s) := fun h => noEndorsement (h aspImage psalm)

/-- II-II.96.4, arg. 3. The objector invokes the sanctity of the divine word by comparison with relics. To transfer a permission from one mode of carrying to another requires the same ground of reverence. -/
theorem the_comparison_with_relics_requires_a_common_ground_for_the_proposed_use
    {A : Type}
    (honorsSacredObject permittedCarrying : A → Prop)
    (relic inscription : A)
    (one : permittedCarrying relic)
    (comparable : honorsSacredObject inscription)
    (transfer : ∀ a, honorsSacredObject a → permittedCarrying relic → permittedCarrying a) :
    permittedCarrying inscription := transfer inscription comparable one

/-- II-II.96.4, s. c.. The contrary contrasts understanding the Gospel with relying on the bare form of writing. Carrying the marks does not establish that the bearer understands or acts on their meaning. -/
theorem chrysostom_asks_whether_the_gospels_efficacy_is_attributed_to_its_meaning_or_to_the_shapes_of_the_letters
    {P : Type}
    (carriesWrittenGospel understandsItsMeaning : P → Prop)
    (bearer : P)
    (carrying : carriesWrittenGospel bearer)
    (missesMeaning : ¬ understandsItsMeaning bearer) :
    ¬ (∀ p, carriesWrittenGospel p → understandsItsMeaning p) := fun h => missesMeaning (h bearer carrying)

/-- II-II.96.4, ad 1. Aquinas distinguishes reverence for God from reliance on an added arbitrary condition. Shared sacred wording need not fix the moral status of two uses. -/
theorem in_the_reply_the_norm_for_sacred_speech_depends_upon_the_ground_of_confidence
    {A : Type}
    (containsSacredWords trustsInFastening appropriate : A → Prop)
    (inscription : A)
    (words : containsSacredWords inscription)
    (misplaced : trustsInFastening inscription)
    (criterion : ∀ a, trustsInFastening a → ¬ appropriate a) :
    ¬ (∀ a, containsSacredWords a → appropriate a) := Aquinas.ObservanceAndCausalGrounds.sacred_words_do_not_license_every_use_of_an_inscription containsSacredWords trustsInFastening appropriate inscription words misplaced criterion

/-- II-II.96.4, ad 2. The reply cites the unjust judge who reluctantly heard the widow. The text’s use of this comparison supplies a counterexample to reading every scriptural simile as moral approval. -/
theorem the_unjust_judge_in_a_parable_demonstrates_that_scriptural_comparison_is_not_commendation
    {S : Type}
    (usedInScripturalComparison conductCommended : S → Prop)
    (unjustJudge : S)
    (parable : usedInScripturalComparison unjustJudge)
    (injustice : ¬ conductCommended unjustJudge) :
    ¬ (∀ s, usedInScripturalComparison s → conductCommended s) := fun h => injustice (h unjustJudge parable)

/-- II-II.96.4, ad 3. Aquinas’s example of a triangular container isolates the feature whose efficacy the observer assumes. Altering the container need not alter the relic or the person it commemorates. -/
theorem a_containers_shape_can_vary_while_the_relic_and_its_referent_stay_the_same
    {V R : Type}
    (relicIn : V → R)
    (triangular : V → Prop)
    (first second : V)
    (sameRelic : relicIn first = relicIn second)
    (triangularCase : triangular first)
    (otherShape : ¬ triangular second) :
    relicIn first = relicIn second ∧ first ≠ second := ⟨sameRelic, fun h => otherShape (h ▸ triangularCase)⟩

/-- II-II.96.4, ad 4. The source includes a fourth reply to the contrary authority. The restriction distinguishes censure of the reliance on marks from a prohibition of every use of written Scripture. -/
theorem the_reply_to_chrysostom_restricts_the_censure_to_prioritizing_graphic_form_over_understanding
    {A : Type}
    (usesWrittenGospel givesPriorityToMarks censuredByThisPassage : A → Prop)
    (reading : A)
    (written : usesWrittenGospel reading)
    (understands : ¬ givesPriorityToMarks reading)
    (scope : ∀ a, censuredByThisPassage a → givesPriorityToMarks a) :
    usesWrittenGospel reading ∧ ¬ censuredByThisPassage reading := ⟨written, fun h => understands (scope reading h)⟩

end Aquinas.WarrantForAReportedSignAndTheMeaningOfWordsDisputed
