import Scholasticism.Aquinas.SupplementPublicAuthorityAndHomicide

namespace Aquinas.Supplement

/-- ST Suppl. 61.1. The appeal from civil permission (objection 1). -/
theorem civil_permission_transfers_only_if_divine_and_civil_law_are_compared_with_respect_to_the_same_good
    (E : Type)
    (vow : E)
    (civilPermission divinePermission : E → Prop)
    (civilLaw : civilPermission vow)
    (comparison : ∀ x, civilPermission x → divinePermission x)
    : divinePermission vow := comparison vow civilLaw

/-- ST Suppl. 61.1. The ranking invoked from First Corinthians (objection 2). -/
theorem rank_in_a_scale_of_goods_does_not_resolve_a_conflict_with_an_existing_obligation
    (E : Type)
    (marriage religion : E)
    (goodness : E → Nat)
    (canBar : E → E → Prop)
    (ranking : goodness marriage < goodness religion)
    (competingObligation : canBar marriage religion)
    : ¬ (∀ x y, goodness x < goodness y → ¬ canBar x y) := fun h => h marriage religion ranking competingObligation

/-- ST Suppl. 61.1. The analogy between two religious orders (objection 3). -/
theorem a_transfer_among_obligations_to_one_person_does_not_cover_a_change_of_creditor
    (E : Type)
    (firstOrder secondOrder marriage : E)
    (owedTo : E → E)
    (sameChrist : owedTo firstOrder = owedTo secondOrder)
    (otherSpouse : owedTo marriage ≠ owedTo firstOrder)
    : owedTo marriage ≠ owedTo secondOrder := fun h => otherSpouse (h.trans sameChrist.symm)

/-- ST Suppl. 61.1. Temporary abstinence and a permanent undertaking (contrary argument 1). -/
theorem a_duty_of_consent_for_temporal_abstinence_applies_to_the_initial_period_of_a_permanent_vow
    (E : Type)
    (vow initialInterval : E)
    (includedIn : E → E → Prop)
    (permitted consent : E → Prop)
    (partOfVow : includedIn initialInterval vow)
    (agreement : ∀ x, permitted x → consent x)
    (restriction : ∀ x y, includedIn x y → permitted y → permitted x)
    (noAgreement : ¬ consent initialInterval)
    : ¬ permitted vow := fun h => noAgreement (agreement initialInterval (restriction initialInterval vow partOfVow h))

/-- ST Suppl. 61.1. The consent of the party affected (contrary argument 2). -/
theorem a_vow_prejudicing_an_existing_spousal_claim_requires_the_holders_consent
    (E : Type)
    (vow spouse : E)
    (prejudices consents : E → E → Prop)
    (mayVow : E → Prop)
    (claim : prejudices vow spouse)
    (noConsent : ¬ consents spouse vow)
    (justice : ∀ v p, prejudices v p → mayVow v → consents p v)
    : ¬ mayVow vow := fun h => noConsent (justice vow spouse claim h)

/-- ST Suppl. 61.1. Two aspects of an existing union (reply 1). -/
theorem a_consideration_peculiar_to_the_sacramental_order_invalidates_unrestricted_transfer_from_the_civil_order
    (E : Type)
    (civil divine : E)
    (considersSacramentalBond : E → Prop)
    (civilScope : ¬ considersSacramentalBond civil)
    (divineScope : considersSacramentalBond divine)
    : civil ≠ divine := fun h => civilScope (h ▸ divineScope)

/-- ST Suppl. 61.1. The competing lesser good (reply 2). -/
theorem two_goods_may_be_ordered_in_rank_while_their_performance_by_one_agent_is_incompatible
    (E : Type)
    (obligation vow : E)
    (rankOf : E → Nat)
    (canFulfillTogether : E → E → Prop)
    (lesser : rankOf obligation < rankOf vow)
    (incompatible : ¬ canFulfillTogether obligation vow)
    : ∃ x y, rankOf x < rankOf y ∧ ¬ canFulfillTogether x y := ⟨obligation, vow, lesser, incompatible⟩

/-- ST Suppl. 61.1. Different recipients of an undertaking (reply 3). -/
theorem one_recipient_across_two_religious_obligations_does_not_identify_that_recipient_with_a_spouse
    (E : Type)
    (first second domestic : E)
    (owesTo : E → E)
    (sameRecipient : owesTo first = owesTo second)
    (spouseDiffers : owesTo domestic ≠ owesTo second)
    : owesTo first ≠ owesTo domestic := fun h => spouseDiffers (h.symm.trans sameRecipient)

/-- ST Suppl. 61.2. The objector’s account of the sign (objection 1). -/
theorem a_true_sacrament_before_consummation_would_be_fully_indivisible_if_every_true_sacrament_already_signified_the_union_in_the_same_respect
    (E : Type)
    (marriage : E)
    (trueSacrament signifiesIndivisibleUnion fullyIndivisible : E → Prop)
    (presentConsent : trueSacrament marriage)
    (allegedSignification : ∀ x, trueSacrament x → signifiesIndivisibleUnion x)
    (allegedEffect : ∀ x, signifiesIndivisibleUnion x → fullyIndivisible x)
    : fullyIndivisible marriage := allegedEffect marriage (allegedSignification marriage presentConsent)

/-- ST Suppl. 61.2. Transfer by words of present consent (objection 2). -/
theorem the_obligation_claimed_from_present_consent_follows_only_if_the_transfer_is_immediately_unconditional
    (E : Type)
    (union : E)
    (presentConsent completeTransfer presentlyDue : E → Prop)
    (consent : presentConsent union)
    (claimedTransfer : ∀ x, presentConsent x → completeTransfer x)
    (consequence : ∀ x, completeTransfer x → presentlyDue x)
    : presentlyDue union := consequence union (claimedTransfer union consent)

/-- ST Suppl. 61.2. Matthew on what God has joined (objection 3). -/
theorem the_gospel_prohibition_supplies_the_major_premise_while_the_status_of_the_particular_separation_remains_at_issue
    (E : Type)
    (marriage : E)
    (divinelyJoined humanlySeparable : E → Prop)
    (joined : divinelyJoined marriage)
    (gospelReading : ∀ x, divinelyJoined x → ¬ humanlySeparable x)
    : ¬ humanlySeparable marriage := gospelReading marriage joined

/-- ST Suppl. 61.2. The traditional report about John (contrary argument 1). -/
theorem the_report_attributed_to_jerome_counters_a_universal_prohibition_on_a_divine_call_from_a_wedding
    (E : Type)
    (john : E)
    (atWedding called : E → Prop)
    (traditionalReport : atWedding john ∧ called john)
    : ¬ (∀ x, atWedding x → ¬ called x) := fun h => h john traditionalReport.1 traditionalReport.2

/-- ST Suppl. 61.2. Two modes of union with Christ (reply 1). -/
theorem the_two_sacramental_significations_have_distinct_objects_given_the_sources_account_of_grace_and_personal_union
    (E : Type)
    (unionByGrace unionByAssumption : E)
    (admitsDissolution : E → Prop)
    (graceLostBySin : admitsDissolution unionByGrace)
    (humanityInOnePerson : ¬ admitsDissolution unionByAssumption)
    : unionByGrace ≠ unionByAssumption := fun h => humanityInOnePerson (h ▸ graceLostBySin)

/-- ST Suppl. 61.2. A qualified transfer and a period for deliberation (reply 2). -/
theorem the_sources_two_month_interval_provides_time_for_each_of_the_three_reasons_it_enumerates
    (E : Type)
    (deliberation preparation esteem : E)
    (servesDuringInterval : Nat → E → Prop)
    (firstReason : servesDuringInterval 2 deliberation)
    (secondReason : servesDuringInterval 2 preparation)
    (thirdReason : servesDuringInterval 2 esteem)
    : ∃ n, n = 2 ∧ servesDuringInterval n deliberation ∧ servesDuringInterval n preparation ∧ servesDuringInterval n esteem := ⟨2, rfl, firstReason, secondReason, thirdReason⟩

/-- ST Suppl. 61.2. Being and operation (reply 3). -/
theorem first_actuality_and_completion_in_operation_diverge_in_the_unconsummated_case
    (E : Type)
    (marriage : E)
    (firstActuality secondActuality : E → Prop)
    (beingOfBond : firstActuality marriage)
    (operationOutstanding : ¬ secondActuality marriage)
    : ¬ (∀ x, firstActuality x → secondActuality x) := fun h => operationOutstanding (h marriage beingOfBond)

/-- ST Suppl. 61.3. The analogy with a joint vow (objection 1). -/
theorem an_existing_bond_bars_another_marriage_but_a_joint_vow_and_a_single_profession_need_not_preserve_it_alike
    (E : Type)
    (joint unilateral : E)
    (priorBond newMarriageAllowed : E → Prop)
    (jointCase : priorBond joint)
    (claimedAnalogy : priorBond joint → priorBond unilateral)
    (exclusivity : ∀ x, priorBond x → ¬ newMarriageAllowed x)
    : ¬ newMarriageAllowed unilateral := exclusivity unilateral (claimedAnalogy jointCase)

/-- ST Suppl. 61.3. Entry and a possible return (objection 2). -/
theorem permission_to_return_during_the_novitiate_is_incompatible_with_treating_both_spouses_as_already_free_to_contract_again
    (E : Type)
    (novice : E)
    (canResumeFormerBond freeForNewUnion : E → Prop)
    (canReturn : canResumeFormerBond novice)
    (exclusivity : ∀ x, canResumeFormerBond x → ¬ freeForNewUnion x)
    : ¬ freeForNewUnion novice := exclusivity novice canReturn

/-- ST Suppl. 61.3. The decretal on the year of trial (objection 3). -/
theorem the_rejection_of_premature_profession_excludes_release_in_that_case_without_settling_the_effect_of_a_timely_profession
    (E : Type)
    (early timely : E)
    (validProfession : E → Prop)
    (premature : ¬ validProfession early)
    (afterTrial : validProfession timely)
    : early ≠ timely ∧ ¬ (∀ x, ¬ validProfession x) := ⟨fun h => premature (h ▸ afterTrial), fun h => h timely afterTrial⟩

/-- ST Suppl. 61.3. A counsel cannot bind someone by another’s choice (contrary argument 1). -/
theorem one_spouse_cannot_impose_on_the_other_an_obligation_to_a_work_of_perfection_merely_by_choosing_that_work
    (E : Type)
    (continence : E)
    (counsel unilateralPower : E → Prop)
    (classification : counsel continence)
    (limit : ∀ x, counsel x → ¬ unilateralPower x)
    : ¬ unilateralPower continence := limit continence classification

inductive ReligiousUndertaking where
  | commonContinence | novice | prematureProfession | timelyProfession
def releasedToRemarryByProfession (consummated : Bool) (undertaking : ReligiousUndertaking) : Bool :=
  match undertaking with
  | .timelyProfession => !consummated
  | .commonContinence | .novice | .prematureProfession => false
theorem only_a_timely_unilateral_profession_before_consummation_frees_the_other_spouse_to_remarry
    (consummated : Bool) (undertaking : ReligiousUndertaking) :
    releasedToRemarryByProfession consummated undertaking = true ↔
      consummated = false ∧ undertaking = .timelyProfession := by
  cases consummated <;> cases undertaking <;> simp [releasedToRemarryByProfession]

/-- ST Suppl. 61.3. Joint continence preserves the bond (reply 1). -/
theorem when_neither_spouse_renounces_the_bond_a_joint_vow_leaves_it_in_place
    (E : Type)
    (husband wife : E)
    (renounces : E → Prop)
    (bondPersists : Prop)
    (husbandRetains : ¬ renounces husband)
    (wifeRetains : ¬ renounces wife)
    (continuity : ¬ (renounces husband ∨ renounces wife) → bondPersists)
    : bondPersists := continuity (fun hs => hs.elim husbandRetains wifeRetains)

/-- ST Suppl. 61.3. The remaining spouse waits until profession (reply 2). -/
theorem the_novice_who_has_yet_to_profess_has_not_reached_the_event_that_releases_the_other_spouse
    (E : Type)
    (novice : E)
    (professed diedToWorld release : E → Prop)
    (awaitingProfession : ¬ professed novice)
    (spiritualDeath : ∀ x, diedToWorld x → professed x)
    (releaseRequiresDeath : ∀ x, release x → diedToWorld x)
    : ¬ release novice := fun h => awaitingProfession (spiritualDeath novice (releaseRequiresDeath novice h))

/-- ST Suppl. 61.3. A profession made before the prescribed year (reply 3). -/
theorem a_premature_profession_removes_one_obligation_under_the_simple_vow_rule_while_the_impediment_to_remarriage_persists
    (E : Type)
    (premature simpleVow : E)
    (owesPerformance mayRemarry : E → Prop)
    (simpleCase : ¬ owesPerformance simpleVow ∧ ¬ mayRemarry simpleVow)
    (sameDuty : owesPerformance premature ↔ owesPerformance simpleVow)
    (sameBond : mayRemarry premature ↔ mayRemarry simpleVow)
    : ¬ owesPerformance premature ∧ ¬ mayRemarry premature := ⟨fun h => simpleCase.1 (sameDuty.mp h), fun h => simpleCase.2 (sameBond.mp h)⟩

end Aquinas.Supplement
