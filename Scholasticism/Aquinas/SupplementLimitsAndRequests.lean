import Scholasticism.Aquinas.SupplementSuccessiveUnions

namespace Aquinas.Supplement

/-- ST Suppl. 64.1. Jerome and the flesh of the Lamb (objection 1). -/
theorem ritual_unfitness_would_exclude_a_required_act_only_if_every_required_act_preserved_every_liturgical_qualification
    (E : Type)
    (act : E)
    (required preservesFitness : E → Prop)
    (pastoralPremise : ¬ preservesFitness act)
    (generalization : ∀ x, required x → preservesFitness x)
    : ¬ required act := fun h => pastoralPremise (generalization act h)

/-- ST Suppl. 64.1. Harm and the limit of a claim (objection 2). -/
theorem a_request_that_endangers_the_person_falls_outside_a_duty_limited_by_personal_safety
    (E : Type)
    (request : E)
    (preservesPersonalSafety due : E → Prop)
    (danger : ¬ preservesPersonalSafety request)
    (limit : ∀ x, due x → preservesPersonalSafety x)
    : ¬ due request := fun h => danger (limit request h)

/-- ST Suppl. 64.1. The case of a lawful fast (objection 3). -/
theorem a_lawful_act_causing_inability_would_be_wrong_only_if_every_such_inability_were_culpably_self_imposed
    (E : Type)
    (fasting : E)
    (permitted leadsToInability culpable : E → Prop)
    (exampleCase : permitted fasting ∧ leadsToInability fasting)
    (innocence : ∀ x, permitted x → ¬ culpable x)
    : ¬ (∀ x, leadsToInability x → culpable x) := fun h => innocence fasting exampleCase.1 (h fasting exampleCase.2)

/-- ST Suppl. 64.1. An inherited medical argument (objection 4). -/
theorem the_objection_from_illness_requires_treating_an_impediment_to_shared_life_as_an_impediment_to_every_incident_of_marriage
    (E : Type)
    (marriage : E)
    (continuedCohabitation possiblePerformance : E → Prop)
    (objectionPremise : ¬ continuedCohabitation marriage)
    (supposedDependence : ∀ x, possiblePerformance x → continuedCohabitation x)
    : ¬ possiblePerformance marriage := fun h => objectionPremise (supposedDependence marriage h)

/-- ST Suppl. 64.1. The Pauline passages on debt (contrary argument 1). -/
theorem the_analogy_of_debt_requires_an_independent_rule_identifying_what_is_due_between_the_spouses
    (E : Type)
    (spouse other : E)
    (owes mustRender : E → E → Prop)
    (interpretedReciprocity : owes spouse other)
    (ruleFromRomans : ∀ x y, owes x y → mustRender x y)
    : mustRender spouse other := ruleFromRomans spouse other interpretedReciprocity

/-- ST Suppl. 64.1. The remedy ascribed to marriage (contrary argument 2). -/
theorem the_teleological_argument_requires_both_an_assigned_end_and_the_indispensability_of_the_proposed_means
    (E : Type)
    (marriage : E)
    (realizesAssignedEnd includesObligation : E → Prop)
    (assignedRemedy : realizesAssignedEnd marriage)
    (indispensability : ∀ x, realizesAssignedEnd x → includesObligation x)
    : includesObligation marriage := indispensability marriage assignedRemedy

/-- ST Suppl. 64.1. Pastoral advice, ministry and fault (reply 1). -/
theorem the_judges_example_separates_a_required_act_from_eligibility_for_a_further_sacred_office
    (E : Type)
    (judicialAct : E)
    (requiredByOffice preservesLiturgicalFitness : E → Prop)
    (exampleCase : requiredByOffice judicialAct ∧ ¬ preservesLiturgicalFitness judicialAct)
    : ¬ (∀ x, requiredByOffice x → preservesLiturgicalFitness x) := fun h => exampleCase.2 (h judicialAct exampleCase.1)

/-- ST Suppl. 64.1. The person’s preservation has priority (reply 2). -/
theorem what_exceeds_the_limit_set_by_preservation_of_the_other_person_is_an_unjust_exaction_in_the_texts_account
    (E : Type)
    (demand : E)
    (exceedsLimit unjustExaction actuallyOwed : E → Prop)
    (excess : exceedsLimit demand)
    (classification : ∀ x, exceedsLimit x → unjustExaction x)
    (dueLimit : ∀ x, unjustExaction x → ¬ actuallyOwed x)
    : unjustExaction demand ∧ ¬ actuallyOwed demand := ⟨classification demand excess, dueLimit demand (classification demand excess)⟩

/-- ST Suppl. 64.1. Three causes of inability (reply 3). -/
theorem inability_after_prior_fulfilment_and_inability_from_an_innocent_external_cause_do_not_ground_fault_but_the_sources_illicit_cause_does
    (E : Type)
    (earlierFulfilment lawfulCause illicitCause : E)
    (culpableCause : E → Prop)
    (firstInnocent : ¬ culpableCause earlierFulfilment)
    (secondInnocent : ¬ culpableCause lawfulCause)
    (thirdBlamed : culpableCause illicitCause)
    : earlierFulfilment ≠ illicitCause ∧ lawfulCause ≠ illicitCause := ⟨fun h => firstInnocent (h ▸ thirdBlamed), fun h => secondInnocent (h ▸ thirdBlamed)⟩

/-- ST Suppl. 64.1. Different consequences of illness in the source (reply 4). -/
theorem ending_a_betrothal_and_releasing_a_person_from_cohabitation_do_not_entail_dissolution_of_an_existing_marriage
    (E : Type)
    (condition : E)
    (endsBetrothal endsMarriage excusesSharedResidence : E → Prop)
    (threeEffects : endsBetrothal condition ∧ ¬ endsMarriage condition ∧ excusesSharedResidence condition)
    : (endsBetrothal condition ∧ excusesSharedResidence condition) ∧ ¬ endsMarriage condition := ⟨⟨threeEffects.1, threeEffects.2.2⟩, threeEffects.2.1⟩

/-- ST Suppl. 64.2. A positive precept and its time (objection 1). -/
theorem a_duty_at_a_determinate_time_requires_spoken_words_only_if_words_alone_can_identify_that_time
    (E : Type)
    (occasion : E)
    (dueNow expressRequest : E → Prop)
    (noWords : ¬ expressRequest occasion)
    (allegedTimingRule : ∀ x, dueNow x → expressRequest x)
    : ¬ dueNow occasion := fun h => noWords (allegedTimingRule occasion h)

/-- ST Suppl. 64.2. Presuming the better course (objection 2). -/
theorem a_default_presumption_cannot_determine_what_someone_wants_in_the_face_of_contrary_evidence
    (E : Type)
    (person : E)
    (absentSpeech actuallyWishesContinence : E → Prop)
    (countercase : absentSpeech person ∧ ¬ actuallyWishesContinence person)
    : ¬ (∀ x, absentSpeech x → actuallyWishesContinence x) := fun h => countercase.2 (h person countercase.1)

/-- ST Suppl. 64.2. The source’s comparison with a servant (objection 3). -/
theorem the_analogy_of_service_without_instructions_depends_on_the_premise_that_no_duty_of_service_can_become_known_in_another_way
    (E : Type)
    (occasion : E)
    (commanded dutyKnown : E → Prop)
    (noCommand : ¬ commanded occasion)
    (allegedLimit : ∀ x, dutyKnown x → commanded x)
    : ¬ dutyKnown occasion := fun h => noCommand (allegedLimit occasion h)

/-- ST Suppl. 64.2. A request to postpone (objection 4). -/
theorem a_qualified_permission_to_counsel_postponement_does_not_make_every_instance_of_nonperformance_permissible
    (E : Type)
    (first second : E)
    (mayPostpone : E → Prop)
    (reasonableCase : mayPostpone first)
    (otherCase : ¬ mayPostpone second)
    : (∃ x, mayPostpone x) ∧ ¬ (∀ x, mayPostpone x) := ⟨⟨first, reasonableCase⟩, fun h => otherCase (h second)⟩

/-- ST Suppl. 64.2. The physician comparison (contrary argument 1). -/
theorem the_medical_analogy_shows_that_some_entrusted_duties_can_be_known_without_an_explicit_request
    (E : Type)
    (exampleCase : E)
    (hasEntrustedDuty expressRequest : E → Prop)
    (physiciansCase : hasEntrustedDuty exampleCase ∧ ¬ expressRequest exampleCase)
    : ¬ (∀ x, hasEntrustedDuty x → expressRequest x) := fun h => physiciansCase.2 (h exampleCase physiciansCase.1)

/-- ST Suppl. 64.2. The analogy from an office of correction (contrary argument 2). -/
theorem the_comparison_with_a_superior_addresses_the_absence_of_a_request_but_does_not_identify_the_spouses_will
    (E : Type)
    (duty : E)
    (triggered spokenRequest : E → Prop)
    (officeExample : triggered duty ∧ ¬ spokenRequest duty)
    : ¬ (∀ x, triggered x → spokenRequest x) := fun h => officeExample.2 (h duty officeExample.1)

/-- ST Suppl. 64.2. Identifying an occasion (reply 1). -/
theorem an_occasion_can_be_identified_by_specific_evidence_even_where_there_has_been_no_verbal_request
    (E : Type)
    (occasion : E)
    (expressedInWords knownBySigns relevantTime : E → Prop)
    (withoutWords : ¬ expressedInWords occasion)
    (evidence : knownBySigns occasion)
    (authorCriterion : ∀ x, knownBySigns x → relevantTime x)
    : relevantTime occasion ∧ ¬ expressedInWords occasion := ⟨authorCriterion occasion evidence, withoutWords⟩

/-- ST Suppl. 64.2. A defeated presumption (reply 2). -/
theorem a_presumption_licensed_only_in_the_absence_of_counterevidence_cannot_survive_observed_counterevidence
    (E : Type)
    (caseAtIssue : E)
    (presumptionAvailable contraryEvidence : E → Prop)
    (observed : contraryEvidence caseAtIssue)
    (limit : ∀ x, presumptionAvailable x → ¬ contraryEvidence x)
    : ¬ presumptionAvailable caseAtIssue := fun h => limit caseAtIssue h observed

/-- ST Suppl. 64.2. Service beyond what the master sees (reply 3). -/
theorem the_sources_imminent_danger_example_refutes_an_absolute_rule_that_no_service_is_due_without_being_observed_or_ordered
    (E : Type)
    (occasion : E)
    (imminentDanger explicitOrder mustAssist : E → Prop)
    (danger : imminentDanger occasion)
    (noOrder : ¬ explicitOrder occasion)
    (careRule : ∀ x, imminentDanger x → mustAssist x)
    : mustAssist occasion ∧ ¬ explicitOrder occasion := ⟨careRule occasion danger, noOrder⟩

/-- ST Suppl. 64.2. The two limits on persuasion (reply 4). -/
theorem the_historical_permission_to_discuss_postponement_is_limited_by_a_reason_and_by_moderation
    (E : Type)
    (request : E)
    (permissibleDiscussion reasonableGround moderate : E → Prop)
    (permission : permissibleDiscussion request)
    (firstLimit : ∀ x, permissibleDiscussion x → reasonableGround x)
    (secondLimit : ∀ x, permissibleDiscussion x → moderate x)
    : reasonableGround request ∧ moderate request := ⟨firstLimit request permission, secondLimit request permission⟩

end Aquinas.Supplement
