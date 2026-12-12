import Scholasticism.Aquinas.SupplementCommentaryQuestionsOnMarriage

namespace Aquinas.Supplement

/-- ST Suppl. 64.5. Agency and proportion (objection 1). -/
theorem ranking_agent_above_patient_does_not_decide_whether_each_stands_in_the_same_proportion_to_the_respective_role
    (E : Type)
    (agent patient : E)
    (attributedDignity : E → Nat)
    (fulfillsOwnRole : E → Prop)
    (rankAscribed : attributedDignity patient < attributedDignity agent)
    (agentActs : fulfillsOwnRole agent)
    (patientActs : fulfillsOwnRole patient)
    : attributedDignity patient ≠ attributedDignity agent ∧ (fulfillsOwnRole agent ∧ fulfillsOwnRole patient) := ⟨Nat.ne_of_lt rankAscribed, agentActs, patientActs⟩

/-- ST Suppl. 64.5. A difference in the manner of requesting (objection 2). -/
theorem a_difference_in_how_the_request_is_recognized_does_not_decide_equality_of_the_underlying_reciprocal_relation
    (E : Type)
    (husband wife : E)
    (ordinarilySpeaks reciprocalDuty : E → Prop)
    (contrastInRequest : ordinarilySpeaks husband ∧ ¬ ordinarilySpeaks wife)
    (reciprocity : reciprocalDuty husband ∧ reciprocalDuty wife)
    : husband ≠ wife ∧ (reciprocalDuty husband ∧ reciprocalDuty wife) := ⟨fun h => contrastInRequest.2 (h ▸ contrastInRequest.1), reciprocity⟩

/-- ST Suppl. 64.5. The end specified by Genesis (objection 3). -/
theorem the_genesis_argument_establishes_priority_only_relative_to_its_assigned_end
    (E : Type)
    (helper helped : E)
    (forSakeOf : E → E → Prop)
    (priority : E → Nat)
    (readingOfGenesis : forSakeOf helper helped)
    (finalCausePremise : ∀ x y, forSakeOf x y → priority x < priority y)
    : priority helper < priority helped := finalCausePremise helper helped readingOfGenesis

/-- ST Suppl. 64.5. Headship and reciprocal obligations (objection 4). -/
theorem the_headship_argument_needs_an_independent_premise_if_it_is_to_exclude_all_reciprocity_in_office
    (E : Type)
    (head member : E)
    (dutyTo : E → E → Prop)
    (reciprocalOffice : dutyTo head member ∧ dutyTo member head)
    : ¬ (dutyTo member head ∧ ¬ dutyTo head member) := fun h => h.2 reciprocalOffice.1

/-- ST Suppl. 64.5. The parallel wording in First Corinthians (contrary argument 1). -/
theorem pauls_parallel_clauses_assign_each_spouse_the_corresponding_claim_in_the_reciprocal_relation
    (E : Type)
    (husband wife : E)
    (claimOver : E → E → Prop)
    (firstClause : claimOver wife husband)
    (correspondingClause : claimOver husband wife)
    : ∃ x y, claimOver x y ∧ claimOver y x := ⟨husband, wife, correspondingClause, firstClause⟩

/-- ST Suppl. 64.5. A relation of equiparence (contrary argument 2). -/
theorem a_symmetric_relation_of_union_produces_corresponding_standing_for_the_two_parties
    (E : Type)
    (first second : E)
    (joined : E → E → Prop)
    (union : joined first second)
    (relationOfParity : ∀ x y, joined x y → joined y x)
    : joined first second ∧ joined second first := ⟨union, relationOfParity first second union⟩

theorem doubling_two_distinct_quantities_preserves_the_same_proportion_without_equating_the_quantities
    (a b : Nat) : (2*a)*b = (2*b)*a ∧ (1 : Nat) ≠ 2 := by
  constructor
  · rw [Nat.mul_assoc, Nat.mul_comm a b, ← Nat.mul_assoc]
  · decide

/-- ST Suppl. 64.5. Each subject relative to its operation (reply 1). -/
theorem both_the_agent_and_the_patient_can_stand_in_the_same_role_relative_relation_to_the_respective_operations
    (E : Type)
    (agent patient agentsAct patientsReception : E)
    (relatedToItsOwnOperation : E → E → Prop)
    (actorProportion : relatedToItsOwnOperation agent agentsAct)
    (recipientProportion : relatedToItsOwnOperation patient patientsReception)
    : ∃ a b x y, relatedToItsOwnOperation a x ∧ relatedToItsOwnOperation b y := ⟨agent, patient, agentsAct, patientsReception, actorProportion, recipientProportion⟩

/-- ST Suppl. 64.5. An accidental difference in the source’s account (reply 2). -/
theorem a_difference_accidental_to_the_evidence_of_a_request_does_not_establish_a_difference_in_every_duty
    (E : Type)
    (first second : E)
    (usuallyMakesExplicitRequest hasReciprocalDuty : E → Prop)
    (difference : usuallyMakesExplicitRequest first ∧ ¬ usuallyMakesExplicitRequest second)
    (secondObligation : hasReciprocalDuty second)
    : ¬ (∀ x, hasReciprocalDuty x → usuallyMakesExplicitRequest x) ∧ usuallyMakesExplicitRequest first := ⟨fun h => difference.2 (h second secondObligation), difference.1⟩

/-- ST Suppl. 64.5. The scope of the third objection (reply 3). -/
theorem an_inequality_in_magnitude_does_not_negate_equality_of_proportion
    (E : Type)
    (pair : E)
    (equalInMagnitude equalInProportion : E → Prop)
    (twoComparisons : ¬ equalInMagnitude pair ∧ equalInProportion pair)
    : ¬ (∀ x, ¬ equalInMagnitude x → ¬ equalInProportion x) := fun h => h pair twoComparisons.1 twoComparisons.2

/-- ST Suppl. 64.5. The head owes the members its office (reply 4). -/
theorem the_head_and_members_analogy_implies_reciprocal_service_if_each_owes_the_other_its_proper_function
    (E : Type)
    (head members : E)
    (owesService : E → E → Prop)
    (headToMembers : owesService head members)
    (membersToHead : owesService members head)
    : owesService members head ∧ owesService head members := ⟨membersToHead, headToMembers⟩

/-- ST Suppl. 64.6. The objection from an exceptional historical concession (objection 1). -/
theorem one_historical_concession_cannot_yield_a_general_permission_to_make_unilateral_vows_without_a_rule_extending_it
    (E : Type)
    (exceptionalVow ordinaryVow : E)
    (speciallyLicensed lawfulWithoutConsent : E → Prop)
    (specificConcession : speciallyLicensed exceptionalVow)
    (extendsToAll : speciallyLicensed exceptionalVow → lawfulWithoutConsent ordinaryVow)
    : lawfulWithoutConsent ordinaryVow := extendsToAll specificConcession

/-- ST Suppl. 64.6. Refusal of another person’s proposed vow (objection 2). -/
theorem the_argument_that_consent_need_not_be_sought_uses_the_contested_premise_that_refusal_is_always_culpable
    (E : Type)
    (caseAtIssue : E)
    (mayWithholdConsent necessaryToAsk : E → Prop)
    (allegedRestriction : ¬ mayWithholdConsent caseAtIssue)
    (availabilityOfDissent : ∀ x, necessaryToAsk x → mayWithholdConsent x)
    : ¬ necessaryToAsk caseAtIssue := fun h => allegedRestriction (availabilityOfDissent caseAtIssue h)

/-- ST Suppl. 64.6. Requesting and fulfilling a request (objection 3). -/
theorem a_claim_that_one_may_forego_ones_own_request_does_not_itself_establish_a_power_to_waive_anothers_claim
    (E : Type)
    (ownRequest othersClaim : E)
    (controlledBySelf : E → Prop)
    (ownCase : controlledBySelf ownRequest)
    (otherCase : ¬ controlledBySelf othersClaim)
    : ownRequest ≠ othersClaim := fun h => otherCase (h ▸ ownCase)

/-- ST Suppl. 64.6. The comparison with the superior’s command (objection 4). -/
theorem the_power_to_obey_an_established_superior_obligation_does_not_equal_the_power_to_create_a_new_unilateral_obligation
    (E : Type)
    (existingService newVow : E)
    (groundedInPriorDuty : E → Prop)
    (priorObligation : groundedInPriorDuty existingService)
    (proposedChange : ¬ groundedInPriorDuty newVow)
    : existingService ≠ newVow := fun h => proposedChange (h ▸ priorObligation)

/-- ST Suppl. 64.6. Mutual consent for a time of prayer (contrary argument 1). -/
theorem the_pauline_reading_conditions_even_temporary_abstinence_for_prayer_on_agreement_between_the_spouses
    (E : Type)
    (temporaryAbstinence : E)
    (agreed allowedUnderPaulineRule : E → Prop)
    (missingConsent : ¬ agreed temporaryAbstinence)
    (paul : ∀ x, allowedUnderPaulineRule x → agreed x)
    : ¬ allowedUnderPaulineRule temporaryAbstinence := fun h => missingConsent (paul temporaryAbstinence h)

/-- ST Suppl. 64.6. The standing condition on a vow (contrary argument 2). -/
theorem a_vow_cannot_dispose_of_an_entitlement_belonging_to_another_without_that_persons_agreement
    (E : Type)
    (vow holder : E)
    (affectsClaim holderConsents : E → E → Prop)
    (mayVow : E → Prop)
    (otherClaim : affectsClaim vow holder)
    (withholds : ¬ holderConsents holder vow)
    (limit : ∀ v p, affectsClaim v p → mayVow v → holderConsents p v)
    : ¬ mayVow vow := fun h => withholds (limit vow holder otherClaim h)

/-- ST Suppl. 64.6. Scope of the historical exception (reply 1). -/
theorem the_special_institution_discussed_in_the_reply_is_neither_a_general_power_nor_an_automatic_inference_across_the_two_spouses
    (E : Type)
    (husband wife : E)
    (holdsSpecialLicense : E → Prop)
    (medievalCase : holdsSpecialLicense husband ∧ ¬ holdsSpecialLicense wife)
    : ¬ (∀ x, holdsSpecialLicense x) ∧ holdsSpecialLicense husband := ⟨fun h => medievalCase.2 (h wife), medievalCase.1⟩

/-- ST Suppl. 64.6. Two possible intentions in declining (reply 2). -/
theorem protecting_ones_own_claim_is_distinct_from_intending_to_hinder_anothers_spiritual_good
    (E : Type)
    (refusal : E)
    (protectsClaim intendsHindrance : E → Prop)
    (intention : protectsClaim refusal ∧ ¬ intendsHindrance refusal)
    : ¬ (∀ x, protectsClaim x → intendsHindrance x) := fun h => intention.2 (h refusal intention.1)

inductive OpinionOnUnilateralVows where | distinguishesOwnRequest | countsBurdenOfRequest
inductive MaritalRenunciation where | neverRequest | neverFulfill
def permittedByOpinion : OpinionOnUnilateralVows → MaritalRenunciation → Bool
  | .distinguishesOwnRequest, .neverRequest => true
  | _, _ => false
theorem the_two_opinions_on_refraining_from_requests_agree_on_the_prohibition_of_unilateral_nonperformance :
    (∀ opinion, permittedByOpinion opinion .neverFulfill = false) ∧
    permittedByOpinion .distinguishesOwnRequest .neverRequest ≠
      permittedByOpinion .countsBurdenOfRequest .neverRequest := by
  constructor
  · intro opinion
    cases opinion <;> rfl
  · decide

/-- ST Suppl. 64.6. Earlier obligations and limits of the office (reply 4). -/
theorem a_prior_service_obligation_limits_a_later_claim_only_within_the_scope_of_that_prior_obligation
    (E : Type)
    (assigned extra : E)
    (owedToSuperior maySuperiorPrevent : E → Prop)
    (firstWithinScope : owedToSuperior assigned)
    (secondOutside : ¬ owedToSuperior extra)
    (limitedOffice : ∀ x, maySuperiorPrevent x → owedToSuperior x)
    : owedToSuperior assigned ∧ ¬ maySuperiorPrevent extra := ⟨firstWithinScope, fun h => secondOutside (limitedOffice extra h)⟩

end Aquinas.Supplement
