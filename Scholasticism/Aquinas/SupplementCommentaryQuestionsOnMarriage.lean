import Scholasticism.Aquinas.SupplementLimitsAndRequests

namespace Aquinas.Supplement

/-- ST Suppl. 64.3. The proposed parity under the earlier law (objection 1). -/
theorem a_common_ritual_predicate_does_not_imply_an_identical_moral_classification_unless_it_is_the_only_relevant_condition
    (E : Type)
    (first second : E)
    (rituallyUnclean permitted : E → Prop)
    (ritualComparison : rituallyUnclean first ∧ rituallyUnclean second)
    (firstRuling : permitted first)
    (claimedParity : ∀ x y, rituallyUnclean x → rituallyUnclean y → permitted x → permitted y)
    : permitted second := claimedParity first second ritualComparison.1 ritualComparison.2 firstRuling

/-- ST Suppl. 64.3. A comparison of two conditions (objection 2). -/
theorem the_objectors_inference_from_a_graver_condition_assumes_the_ruling_depends_only_on_its_assessed_severity
    (E : Type)
    (leprosy otherCondition : E)
    (attributedSeverity : E → Nat)
    (permitted : E → Prop)
    (comparison : attributedSeverity otherCondition < attributedSeverity leprosy)
    (firstCase : permitted leprosy)
    (proposedTransfer : ∀ x y, attributedSeverity x < attributedSeverity y → permitted y → permitted x)
    : permitted otherCondition := proposedTransfer otherCondition leprosy comparison firstCase

/-- ST Suppl. 64.3. A challenge to the author’s alleged ground (objection 3). -/
theorem the_objection_from_sterility_depends_on_treating_present_infertility_as_certain_for_the_whole_relevant_period
    (E : Type)
    (person : E)
    (noPossibilityOfConception allegedGroundCanApply : E → Prop)
    (assertedCertainty : noPossibilityOfConception person)
    (groundRequiresPossibility : ∀ x, noPossibilityOfConception x → ¬ allegedGroundCanApply x)
    : ¬ allegedGroundCanApply person := groundRequiresPossibility person assertedCertainty

/-- ST Suppl. 64.3. Augustine’s reading of the repeated prohibition (contrary argument 1). -/
theorem the_appeal_to_repetition_in_leviticus_yields_a_literal_reading_only_with_augustines_interpretive_principle
    (E : Type)
    (prohibition : E)
    (restated literalApplication : E → Prop)
    (repeatedInLeviticus : restated prohibition)
    (augustinesReading : ∀ x, restated x → literalApplication x)
    : literalApplication prohibition := augustinesReading prohibition repeatedInLeviticus

/-- ST Suppl. 64.3. The image in Isaiah and the gloss attributed to Jerome (contrary argument 2). -/
theorem the_claim_about_future_children_is_an_additional_premise_of_the_commentary_on_isaiah
    (E : Type)
    (isaiah gloss : E)
    (usesImage assertsPhysicalCause : E → Prop)
    (biblicalImage : usesImage isaiah)
    (glossSuppliesCause : assertsPhysicalCause gloss)
    (absentFromVerse : ¬ assertsPhysicalCause isaiah)
    : (∃ x, usesImage x ∧ ¬ assertsPhysicalCause x) ∧ (∃ x, assertsPhysicalCause x) := ⟨⟨isaiah, biblicalImage, absentFromVerse⟩, ⟨gloss, glossSuppliesCause⟩⟩

/-- ST Suppl. 64.3. Differences the author considered material (reply 1). -/
theorem differences_in_duration_and_the_sources_assessment_of_fertility_block_a_transfer_based_on_ritual_classification_alone
    (E : Type)
    (maleCase ordinaryCycle : E)
    (persistent deemedFertile : E → Prop)
    (contrastInDuration : persistent maleCase ∧ ¬ persistent ordinaryCycle)
    (contrastInAssessment : ¬ deemedFertile maleCase ∧ deemedFertile ordinaryCycle)
    : maleCase ≠ ordinaryCycle ∧ ¬ (∀ x, persistent x → deemedFertile x) := ⟨fun h => contrastInDuration.2 (h ▸ contrastInDuration.1), fun h => contrastInAssessment.1 (h maleCase contrastInDuration.1)⟩

/-- ST Suppl. 64.3. A change over time and an inference to necessity (reply 3). -/
theorem variation_over_time_invalidates_the_inference_from_present_infertility_to_permanent_infertility
    (E : Type)
    (person : E)
    (atEarlierTime atLaterTime : E → Prop)
    (earlier : ¬ atEarlierTime person)
    (laterState : atLaterTime person)
    : ¬ (∀ x, ¬ atEarlierTime x → ¬ atLaterTime x) := fun h => h person earlier laterState

/-- ST Suppl. 64.4. The paired subjects of Leviticus 20 (objection 1). -/
theorem a_common_penal_description_in_leviticus_applies_equally_only_if_both_parties_in_the_case_satisfy_its_conditions
    (E : Type)
    (first second : E)
    (withinVoluntaryCase liableUnderAncientRule : E → Prop)
    (bothVoluntary : withinVoluntaryCase first ∧ withinVoluntaryCase second)
    (ancientRule : ∀ x, withinVoluntaryCase x → liableUnderAncientRule x)
    : liableUnderAncientRule first ∧ liableUnderAncientRule second := ⟨ancientRule first bothVoluntary.1, ancientRule second bothVoluntary.2⟩

/-- ST Suppl. 64.4. Participation and assent in Romans (objection 2). -/
theorem the_pauline_principle_about_assent_applies_through_an_actual_act_of_will
    (E : Type)
    (person : E)
    (assentsToWrong sharesBlame : E → Prop)
    (assertedAssent : assentsToWrong person)
    (paulinePremise : ∀ x, assentsToWrong x → sharesBlame x)
    : sharesBlame person := paulinePremise person assertedAssent

/-- ST Suppl. 64.4. A comparison of feared harms (objection 3). -/
theorem a_precaution_justified_by_an_anticipated_harm_presupposes_an_assessment_of_the_alternative
    (E : Type)
    (proposed alternative : E)
    (attributedDanger : E → Nat)
    (comparison : attributedDanger alternative < attributedDanger proposed)
    : ¬ attributedDanger proposed ≤ attributedDanger alternative := Nat.not_le_of_gt comparison

/-- ST Suppl. 64.4. A reading of the scope of 1 Corinthians 7 (contrary argument 1). -/
theorem the_conclusion_assigned_to_first_corinthians_requires_a_reading_about_the_scope_of_the_marital_claim
    (E : Type)
    (specificCase : E)
    (coveredBySourceReading allegedHistoricalDuty : E → Prop)
    (scopeAssumed : coveredBySourceReading specificCase)
    (authorReads : ∀ x, coveredBySourceReading x → allegedHistoricalDuty x)
    : allegedHistoricalDuty specificCase := authorReads specificCase scopeAssumed

/-- ST Suppl. 64.4. The conditional concern of the second contrary (contrary argument 2). -/
theorem a_possibility_in_the_contrarys_argument_is_weaker_than_a_necessary_future_outcome
    (E : Type)
    (situation : E)
    (possibleFault certainFault : E → Prop)
    (possibility : possibleFault situation)
    (noNecessity : ¬ certainFault situation)
    : ¬ (∀ x, possibleFault x → certainFault x) := fun h => noNecessity (h situation possibility)

/-- ST Suppl. 64.4. Coercion and the Levitical objection (reply 1). -/
theorem where_either_party_did_not_will_the_act_the_two_parties_do_not_both_fulfil_the_replys_voluntariness_condition
    (E : Type)
    (first second : E)
    (willinglyConsents : E → Prop)
    (unwillingSecond : ¬ willinglyConsents second)
    : ¬ (willinglyConsents first ∧ willinglyConsents second) := fun h => unwillingSecond h.2

/-- ST Suppl. 64.4. Consent belongs to the will (reply 2). -/
theorem an_unwilling_person_does_not_assent_to_anothers_wrong_merely_by_undergoing_it
    (E : Type)
    (person : E)
    (assents wills : E → Prop)
    (unwilling : ¬ wills person)
    (assentRequiresWill : ∀ x, assents x → wills x)
    : ¬ assents person := fun h => unwilling (assentRequiresWill person h)

/-- ST Suppl. 64.4. The limits of the danger analogy (reply 3). -/
theorem reversing_the_order_of_the_two_foreseen_dangers_reverses_the_ground_of_the_analogy
    (E : Type)
    (first alternative : E)
    (estimatedDanger : E → Nat)
    (revisedComparison : estimatedDanger first < estimatedDanger alternative)
    : ¬ estimatedDanger alternative < estimatedDanger first := Nat.lt_asymm revisedComparison

/-- ST Suppl. 64.4. Two opinions and an asymmetry of certainty. -/
theorem a_contingent_future_child_and_a_certain_present_personal_danger_do_not_have_the_same_epistemic_status
    (E : Type)
    (personalRisk futureChildRisk : E)
    (certainInThisCase : E → Prop)
    (dangerAsPosited : certainInThisCase personalRisk)
    (noCertainChild : ¬ certainInThisCase futureChildRisk)
    : personalRisk ≠ futureChildRisk := fun h => noCertainChild (h ▸ dangerAsPosited)

end Aquinas.Supplement
