import Scholasticism.Aquinas.SupplementSealAndParticipation

namespace Aquinas.Supplement

/-- ST Suppl. 11.4. Two capacities to give permission (objection 1). -/
theorem the_superior_power_argument_requires_the_pope_and_the_penitent_to_be_compared_in_the_same_capacity
    (E : Type)
    (pope penitent : E)
    (canAuthorizeThisCommunication : E → Prop)
    (papalLimit : ¬ canAuthorizeThisCommunication pope)
    (assumedHierarchy : canAuthorizeThisCommunication penitent → canAuthorizeThisCommunication pope)
    : ¬ canAuthorizeThisCommunication penitent := fun h => papalLimit (assumedHierarchy h)

/-- ST Suppl. 11.4. A rule for the good of the whole Church (objection 2). -/
theorem an_individual_cannot_waive_the_common_rule_on_the_assumption_that_authorization_changes_the_rule_itself
    (E : Type)
    (permission : E)
    (changesCommonRule lawfulIndividualAct : E → Prop)
    (assumedEffect : changesCommonRule permission)
    (publicGood : ∀ x, lawfulIndividualAct x → ¬ changesCommonRule x)
    : ¬ lawfulIndividualAct permission := fun h => publicGood permission h assumedEffect

/-- ST Suppl. 11.4. The risk of a fabricated license (objection 3). -/
theorem a_false_claim_of_permission_can_produce_impunity_only_if_claiming_it_suffices_as_evidence
    (E : Type)
    (falseClaim : E)
    (claimsPermission hasAdequateEvidence acceptedDefense : E → Prop)
    (claim : claimsPermission falseClaim)
    (inadequate : ¬ hasAdequateEvidence falseClaim)
    (proposedDefense : ∀ x, claimsPermission x → acceptedDefense x)
    : acceptedDefense falseClaim ∧ ¬ hasAdequateEvidence falseClaim := ⟨proposedDefense falseClaim claim, inadequate⟩

/-- ST Suppl. 11.4. The position of a new hearer (objection 4). -/
theorem further_publication_would_follow_only_if_the_new_hearer_acquired_unrestricted_liberty
    (E : Type)
    (recipient : E)
    (hearsThroughPermission mayPublish : E → Prop)
    (newHearing : hearsThroughPermission recipient)
    (presumedLicense : ∀ x, hearsThroughPermission x → mayPublish x)
    : mayPublish recipient := presumedLicense recipient newHearing

/-- ST Suppl. 11.4. A referral made with consent (contrary argument 1). -/
theorem the_historical_referral_letter_supplies_a_case_of_communication_with_the_penitents_will
    (E : Type)
    (referral : E)
    (penitentConsents lawfullyCommunicates : E → Prop)
    (permission : penitentConsents referral)
    (letter : lawfullyCommunicates referral)
    : ∃ x, penitentConsents x ∧ lawfullyCommunicates x := ⟨referral, permission, letter⟩

/-- ST Suppl. 11.4. Doing through another what one may do oneself (contrary argument 2). -/
theorem the_argument_by_agency_requires_the_priest_to_be_communicating_on_the_penitents_behalf
    (E : Type)
    (penitent priest : E)
    (mayDiscloseOwn : E → Prop)
    (communicatesFor : E → E → Prop)
    (authorizedAgent : E → E → Prop)
    (ownDisclosure : mayDiscloseOwn penitent)
    (agency : communicatesFor priest penitent)
    (delegation : ∀ x y, mayDiscloseOwn y → communicatesFor x y → authorizedAgent x y)
    : authorizedAgent priest penitent := delegation priest penitent ownDisclosure agency

/-- ST Suppl. 11.4. Who can supply the new communication? (reply 1). -/
theorem an_informants_ability_to_create_another_source_is_distinct_from_a_superiors_authority
    (E : Type)
    (penitent pope : E)
    (canSupplyIndependentCommunication : E → Prop)
    (informant : canSupplyIndependentCommunication penitent)
    (jurisdictionOnly : ¬ canSupplyIndependentCommunication pope)
    : penitent ≠ pope := fun h => jurisdictionOnly (h ▸ informant)

/-- ST Suppl. 11.4. The common rule remains in force (reply 2). -/
theorem the_continuing_confessional_restriction_is_compatible_with_an_independent_permission_in_the_medieval_model
    (E : Type)
    (caseOfPermission : E)
    (sacramentalSourceRestricted ordinarySourceAuthorized : E → Prop)
    (sealRemains : sacramentalSourceRestricted caseOfPermission)
    (newMode : ordinarySourceAuthorized caseOfPermission)
    : ∃ x, sacramentalSourceRestricted x ∧ ordinarySourceAuthorized x := ⟨caseOfPermission, sealRemains, newMode⟩

/-- ST Suppl. 11.4. Who bears the burden of proof? (reply 3). -/
theorem a_claim_without_proof_cannot_satisfy_the_burden_assigned_to_the_accused_minister
    (E : Type)
    (claim : E)
    (evidenced acceptedAsConsent : E → Prop)
    (lackOfProof : ¬ evidenced claim)
    (burden : ∀ x, acceptedAsConsent x → evidenced x)
    : ¬ acceptedAsConsent claim := fun h => lackOfProof (burden claim h)

/-- ST Suppl. 11.4. The interpreter as comparison (reply 4). -/
theorem a_limited_recipient_can_participate_in_a_confidential_act_without_having_permission_to_publish
    (E : Type)
    (hearer : E)
    (participatesInConfidence unrestrictedRelease mayPublish : E → Prop)
    (limitedHearing : participatesInConfidence hearer)
    (noRelease : ¬ unrestrictedRelease hearer)
    (scope : ∀ x, participatesInConfidence x → mayPublish x → unrestrictedRelease x)
    : ¬ mayPublish hearer := fun h => noRelease (scope hearer limitedHearing h)

/-- ST Suppl. 11.5. Does identity of content settle the case? (objection 1). -/
theorem a_rule_indexed_only_by_content_would_forbid_every_report_of_a_fact_once_confessed
    (E : Type)
    (fact : E)
    (onceConfessed externallyReportable : E → Prop)
    (source : onceConfessed fact)
    (contentOnly : ∀ f, onceConfessed f → ¬ externallyReportable f)
    : ¬ externallyReportable fact := contentOnly fact source

/-- ST Suppl. 11.5. The comparison with an absolute promise (objection 2). -/
theorem an_unqualified_promise_about_content_would_survive_later_independent_learning
    (E : Type)
    (fact : E)
    (promisedAbsoluteSilence learnedElsewhere mayReportExternally : E → Prop)
    (broadPromise : promisedAbsoluteSilence fact)
    (independent : learnedElsewhere fact)
    (obligation : ∀ f, promisedAbsoluteSilence f → ¬ mayReportExternally f)
    : learnedElsewhere fact ∧ ¬ mayReportExternally fact := ⟨independent, obligation fact broadPromise⟩

/-- ST Suppl. 11.5. The stronger mode of knowledge (objection 3). -/
theorem a_more_dignified_mode_would_eliminate_a_second_mode_only_under_an_absorption_principle
    (E : Type)
    (fact : E)
    (knownSacramentally knownIndependently : E → Prop)
    (firstMode : knownSacramentally fact)
    (proposedAbsorption : ∀ f, knownSacramentally f → ¬ knownIndependently f)
    : ¬ knownIndependently fact := proposedAbsorption fact firstMode

/-- ST Suppl. 11.5. A possible scandal (objection 4). -/
theorem the_argument_from_scandal_presupposes_an_unqualified_duty_to_avoid_every_such_risk
    (E : Type)
    (report : E)
    (risksScandal mayBeRequiredByJustice : E → Prop)
    (risk : risksScandal report)
    (absoluteRule : ∀ x, risksScandal x → ¬ mayBeRequiredByJustice x)
    : ¬ mayBeRequiredByJustice report := absoluteRule report risk

/-- ST Suppl. 11.5. Limits on imposing a new obligation (contrary argument 1). -/
theorem a_penitents_confession_does_not_confer_an_authority_to_impose_a_new_command_over_prior_observation
    (E : Type)
    (penitent : E)
    (privatePerson mayImposeNewObligation superior : E → Prop)
    (person : privatePerson penitent)
    (noJurisdiction : ¬ superior penitent)
    (command : ∀ x, mayImposeNewObligation x → superior x)
    : privatePerson penitent ∧ ¬ mayImposeNewObligation penitent := ⟨person, fun h => noJurisdiction (command penitent h)⟩

/-- ST Suppl. 11.5. The already adjudicated case (contrary argument 2). -/
theorem a_later_confession_cannot_cancel_a_duty_of_judgment_on_evidence_already_established_in_the_external_forum
    (E : Type)
    (caseOfConviction : E)
    (validExternalEvidence dutyOfJudgment laterConfession : E → Prop)
    (conviction : validExternalEvidence caseOfConviction)
    (orderOfJustice : ∀ x, validExternalEvidence x → dutyOfJudgment x)
    (later : laterConfession caseOfConviction)
    : dutyOfJudgment caseOfConviction ∧ laterConfession caseOfConviction := ⟨orderOfJustice caseOfConviction conviction, later⟩

/-- ST Suppl. 11.5. The source that the statement asserts (reply 1). -/
theorem asserting_an_independent_eyewitness_source_need_not_assert_a_confessional_source
    (E : Type)
    (statement : E)
    (professesSight professesConfessionalHearing : E → Prop)
    (testimony : professesSight statement)
    (limitedClaim : ¬ professesConfessionalHearing statement)
    : ¬ (∀ x, professesSight x → professesConfessionalHearing x) := fun h => limitedClaim (h statement testimony)

/-- ST Suppl. 11.5. What is never to be said (reply 2). -/
theorem a_duty_never_to_reveal_the_confessional_source_does_not_identify_speech_on_an_independent_source_with_that_revelation
    (E : Type)
    (report : E)
    (identifiesConfessionalSource restsOnIndependentEvidence : E → Prop)
    (testimony : restsOnIndependentEvidence report)
    (restrictedToExternalSource : ¬ identifiesConfessionalSource report)
    : ∃ x, restsOnIndependentEvidence x ∧ ¬ identifiesConfessionalSource x := ⟨report, testimony, restrictedToExternalSource⟩

/-- ST Suppl. 11.5. Distinct sources without opposition (reply 3). -/
theorem coexistence_of_two_ways_of_knowing_excludes_their_logical_opposition
    (E : Type)
    (fact : E)
    (knownAsMinister knownBySight : E → Prop)
    (sacrament : knownAsMinister fact)
    (observation : knownBySight fact)
    : ¬ (∀ f, knownAsMinister f → ¬ knownBySight f) := fun h => h fact sacrament observation

/-- ST Suppl. 11.5. The scope of both obligations (reply 4). -/
theorem avoiding_scandal_and_maintaining_justice_can_both_constrain_a_report_based_on_external_evidence
    (E : Type)
    (report : E)
    (independentlyGrounded justiceRequires mustMinimizeScandal : E → Prop)
    (independent : independentlyGrounded report)
    (necessity : justiceRequires report)
    (care : ∀ x, independentlyGrounded x → justiceRequires x → mustMinimizeScandal x)
    : justiceRequires report ∧ mustMinimizeScandal report := ⟨necessity, care report independent necessity⟩

end Aquinas.Supplement
