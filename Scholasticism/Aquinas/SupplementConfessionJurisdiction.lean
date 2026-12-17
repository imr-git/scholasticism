import Scholasticism.Aquinas.SupplementConfessionMinisters

namespace Aquinas.Supplement

/-- ST Suppl. 8.4. Gregory’s grant to monastic priests (objection 1). -/
theorem the_argument_from_monastic_priests_requires_absolution_without_entrusted_jurisdiction
    (E : Type)
    (monk : E)
    (canAbsolve assignedCare : E → Prop)
    (grantReadBroadly : canAbsolve monk)
    (assumedAbsence : ¬ assignedCare monk)
    : ¬ (∀ x, canAbsolve x → assignedCare x) := fun h => assumedAbsence (h monk grantReadBroadly)

/-- ST Suppl. 8.4. A comparison with Eucharistic consecration (objection 2). -/
theorem the_parallel_with_consecration_needs_the_same_jurisdictional_condition_for_both_acts
    (E : Type)
    (priest : E)
    (canConsecrate canAbsolveAny : E → Prop)
    (ordination : canConsecrate priest)
    (proposedParallel : ∀ x, canConsecrate x → canAbsolveAny x)
    : canAbsolveAny priest := proposedParallel priest ordination

/-- ST Suppl. 8.4. The choice of a discreet priest (objection 3). -/
theorem free_choice_of_a_discreet_confessor_would_exclude_assignment_only_if_the_choice_were_unqualified
    (E : Type)
    (minister : E)
    (freelyChosen authorizedBySuperior : E → Prop)
    (selection : freelyChosen minister)
    (unrestricted : ¬ authorizedBySuperior minister)
    : ¬ (∀ x, freelyChosen x → authorizedBySuperior x) := fun h => unrestricted (h minister selection)

/-- ST Suppl. 8.4. The case of a prelate (objection 4). -/
theorem an_office_without_an_ordinary_superior_would_preclude_a_confessor_only_if_the_two_relations_coincided
    (E : Type)
    (prelate : E)
    (hasOrdinarySuperior hasConfessorByLaw : E → Prop)
    (rank : ¬ hasOrdinarySuperior prelate)
    (identification : ∀ x, hasConfessorByLaw x → hasOrdinarySuperior x)
    : ¬ hasConfessorByLaw prelate := fun h => rank (identification prelate h)

/-- ST Suppl. 8.4. A danger to charity (objection 5). -/
theorem an_unconditional_requirement_is_incompatible_with_a_case_where_it_would_defeat_charity
    (E : Type)
    (dangerousCase : E)
    (harmsCharity unconditionallyRequired : E → Prop)
    (risk : harmsCharity dangerousCase)
    (endOfRule : ∀ x, unconditionallyRequired x → ¬ harmsCharity x)
    : ¬ unconditionallyRequired dangerousCase := fun h => endOfRule dangerousCase h risk

/-- ST Suppl. 8.4. An obstacle to approaching the sacrament (objection 6). -/
theorem an_exclusive_assignment_can_create_an_obstacle_when_fear_or_shame_prevents_approach
    (E : Type)
    (penitent : E)
    (deterredByExclusiveAssignment canActuallyApproach : E → Prop)
    (fear : deterredByExclusiveAssignment penitent)
    (practicalBarrier : ∀ x, deterredByExclusiveAssignment x → ¬ canActuallyApproach x)
    : ∃ x, ¬ canActuallyApproach x := ⟨penitent, practicalBarrier penitent fear⟩

/-- ST Suppl. 8.4. The terms of Innocent’s decree (contrary argument 1). -/
theorem the_decretals_obligation_combines_an_appointed_confessor_and_an_annual_occasion
    (E F : Type)
    (penitent : E)
    (appointed : F)
    (annualConfession : E → F → Prop)
    (subjectToDecree : E → Prop)
    (subject : subjectToDecree penitent)
    (statute : ∀ x, subjectToDecree x → annualConfession x appointed)
    : ∃ x, annualConfession x appointed := ⟨penitent, statute penitent subject⟩

/-- ST Suppl. 8.4. Parish and diocese (contrary argument 2). -/
theorem the_diocesan_boundary_supplies_a_parochial_analogy_only_through_a_rule_of_scope
    (E : Type)
    (unauthorizedAct : E)
    (crossesDiocese crossesParish forbiddenInDiocese forbiddenInParish : E → Prop)
    (diocese : crossesDiocese unauthorizedAct)
    (parish : crossesParish unauthorizedAct)
    (canon : ∀ x, crossesDiocese x → forbiddenInDiocese x)
    (analogicalRule : ∀ x, forbiddenInDiocese x → crossesParish x → forbiddenInParish x)
    : forbiddenInParish unauthorizedAct := analogicalRule unauthorizedAct (canon unauthorizedAct diocese) parish

/-- ST Suppl. 8.4. A monk with an assigned charge (reply 1). -/
theorem monastic_status_can_coexist_with_an_entrusted_parish_and_the_power_to_absolve
    (E : Type)
    (monk : E)
    (monastic entrustedJurisdiction mayAbsolve : E → Prop)
    (state : monastic monk)
    (parish : entrustedJurisdiction monk)
    (authority : ∀ x, entrustedJurisdiction x → mayAbsolve x)
    : monastic monk ∧ mayAbsolve monk := ⟨state, authority monk parish⟩

/-- ST Suppl. 8.4. Command over a person (reply 2). -/
theorem an_act_not_requiring_command_over_a_person_fails_to_model_judicial_absolution_in_that_respect
    (E : Type)
    (consecration penance : E)
    (requiresPersonalCommand : E → Prop)
    (eucharist : ¬ requiresPersonalCommand consecration)
    (judgmentOfPenitent : requiresPersonalCommand penance)
    : consecration ≠ penance := fun h => eucharist (h ▸ judgmentOfPenitent)

/-- ST Suppl. 8.4. Choice with permission (reply 3). -/
theorem a_permitted_choice_can_depend_on_authorization_instead_of_lying_wholly_with_the_chooser
    (E : Type)
    (alternative : E)
    (suitable hasPermission permittedChoice : E → Prop)
    (apt : suitable alternative)
    (authorization : hasPermission alternative)
    (remedy : ∀ x, suitable x → hasPermission x → permittedChoice x)
    : ∃ x, permittedChoice x ∧ hasPermission x := ⟨alternative, remedy alternative apt authorization, authorization⟩

/-- ST Suppl. 8.4. Authority by lawful selection (reply 4). -/
theorem a_preferred_confessor_can_have_judicial_standing_toward_a_previously_higher_ranked_person
    (E : Type)
    (prelate chosen : E)
    (choosesByLaw judgesAsPenitent : E → E → Prop)
    (selection : choosesByLaw prelate chosen)
    (office : ∀ x y, choosesByLaw x y → judgesAsPenitent y x)
    : choosesByLaw prelate chosen ∧ judgesAsPenitent chosen prelate := ⟨selection, office prelate chosen selection⟩

/-- ST Suppl. 8.4. Recourse under a credible danger (reply 5). -/
theorem reasonable_danger_and_unavailable_permission_can_place_the_penitent_under_the_emergency_rule
    (E : Type)
    (caseOfRisk : E)
    (credibleDanger canObtainPermission recourseAsNoPriest : E → Prop)
    (risk : credibleDanger caseOfRisk)
    (unavailable : ¬ canObtainPermission caseOfRisk)
    (equity : ∀ x, credibleDanger x → ¬ canObtainPermission x → recourseAsNoPriest x)
    : recourseAsNoPriest caseOfRisk := equity caseOfRisk risk unavailable

/-- ST Suppl. 8.4. An assigned priest and reasonable access (reply 6). -/
theorem accessibility_of_permission_can_reconcile_ordinary_assignment_with_access_to_another_confessor
    (E : Type)
    (person : E)
    (ordinarilyAssigned canRequestPermission grantedLeave approvedAlternative : E → Prop)
    (assignment : ordinarilyAssigned person)
    (access : canRequestPermission person)
    (actualPermission : grantedLeave person)
    (exercise : ∀ x, canRequestPermission x → grantedLeave x → approvedAlternative x)
    : ordinarilyAssigned person ∧ approvedAlternative person := ⟨assignment, exercise person access actualPermission⟩

/-- ST Suppl. 8.5. A claim of prejudice (objection 1). -/
theorem delegation_would_be_impossible_on_the_assumption_that_it_wrongs_the_parish_priest
    (E : Type)
    (grant : E)
    (harmsPrivateRight validPrivilege : E → Prop)
    (allegedPrejudice : harmsPrivateRight grant)
    (limit : ∀ x, validPrivilege x → ¬ harmsPrivateRight x)
    : ¬ validPrivilege grant := fun h => limit grant h allegedPrejudice

/-- ST Suppl. 8.5. The shepherd’s obligation (objection 2). -/
theorem an_authorization_that_thwarted_a_divine_command_would_exceed_human_power
    (E : Type)
    (grant : E)
    (defeatsPastoralDuty validGrant : E → Prop)
    (assertedObstacle : defeatsPastoralDuty grant)
    (authorityLimit : ∀ x, validGrant x → ¬ defeatsPastoralDuty x)
    : ¬ validGrant grant := fun h => authorityLimit grant h assertedObstacle

/-- ST Suppl. 8.5. A conflict of commands (objection 3). -/
theorem independent_judges_with_incompatible_commands_cannot_both_be_obeyed_in_every_respect
    (E : Type)
    (action : E)
    (requiredByFirst forbiddenBySecond performs : E → Prop)
    (orders : requiredByFirst action)
    (forbids : forbiddenBySecond action)
    : ¬ ((∀ x, requiredByFirst x → performs x) ∧ (∀ x, forbiddenBySecond x → ¬ performs x)) := fun h => h.2 action forbids (h.1 action orders)

/-- ST Suppl. 8.5. A second confession after delegation (objection 4). -/
theorem the_repetition_argument_requires_the_ordinary_priest_to_be_entitled_to_a_second_full_confession
    (E : Type)
    (delegation : E)
    (requiresRepeat validDelegation : E → Prop)
    (repeatDemand : requiresRepeat delegation)
    (objection : ∀ x, validDelegation x → ¬ requiresRepeat x)
    : ¬ validDelegation delegation := fun h => objection delegation h repeatDemand

/-- ST Suppl. 8.5. Delegating a competent act (contrary argument 1). -/
theorem a_bishop_can_delegate_a_judgment_he_can_render_to_an_appropriately_ordained_recipient
    (E F : Type)
    (bishop priest : E)
    (caseToHear : F)
    (mayHear receivesCommission : E → F → Prop)
    (sufficientlyOrdained : E → Prop)
    (episcopalScope : mayHear bishop caseToHear)
    (qualification : sufficientlyOrdained priest)
    (delegation : ∀ x y z, mayHear x z → sufficientlyOrdained y → receivesCommission y z)
    : receivesCommission priest caseToHear := delegation bishop priest caseToHear episcopalScope qualification

/-- ST Suppl. 8.5. Permission from a superior (contrary argument 2). -/
theorem authorization_within_a_subordinate_office_can_also_lie_with_a_superior
    (E : Type)
    (pastor bishop : E)
    (mayGiveLeave : E → Prop)
    (above : E → E → Prop)
    (localPower : mayGiveLeave pastor)
    (rank : above bishop pastor)
    (hierarchy : ∀ x y, above x y → mayGiveLeave y → mayGiveLeave x)
    : mayGiveLeave bishop := hierarchy bishop pastor rank localPower

/-- ST Suppl. 8.5. A common source of jurisdiction (contrary argument 3). -/
theorem the_same_episcopal_grant_can_authorize_another_priest_to_hear_the_same_people
    (E F : Type)
    (ordinary delegate bishop : E)
    (flock : F)
    (confers : E → E → F → Prop)
    (mayHear : E → F → Prop)
    (ordinaryGrant : confers bishop ordinary flock)
    (delegatedGrant : confers bishop delegate flock)
    (efficacy : ∀ x, confers bishop x flock → mayHear x flock)
    : mayHear ordinary flock ∧ mayHear delegate flock := ⟨efficacy ordinary ordinaryGrant, efficacy delegate delegatedGrant⟩

/-- ST Suppl. 8.5. For whose benefit is jurisdiction entrusted? (reply 1). -/
theorem a_power_entrusted_for_the_people_is_not_a_personal_benefit_injured_by_every_delegation
    (E : Type)
    (jurisdiction : E)
    (conferredForPersonalBenefit delegationInfringesPersonalEntitlement : E → Prop)
    (publicEnd : ¬ conferredForPersonalBenefit jurisdiction)
    (prejudice : ∀ x, delegationInfringesPersonalEntitlement x → conferredForPersonalBenefit x)
    : ¬ delegationInfringesPersonalEntitlement jurisdiction := fun h => publicEnd (prejudice jurisdiction h)

/-- ST Suppl. 8.5. Two standards of pastoral knowledge (reply 2). -/
theorem reliance_on_the_penitents_testimony_can_supply_pastoral_knowledge_without_a_second_hearing
    (E : Type)
    (parishioner : E)
    (reportsAuthorizedAbsolution mayCreditReport sufficientForThisKnowledge : E → Prop)
    (report : reportsAuthorizedAbsolution parishioner)
    (internalForum : mayCreditReport parishioner)
    (epistemicRule : ∀ x, reportsAuthorizedAbsolution x → mayCreditReport x → sufficientForThisKnowledge x)
    : sufficientForThisKnowledge parishioner := epistemicRule parishioner report internalForum

/-- ST Suppl. 8.5. Hierarchical and coordinate judges (reply 3). -/
theorem ordered_authority_allows_an_inferior_and_a_superior_to_have_jurisdiction_without_equal_rank
    (E : Type)
    (ordinary superior : E)
    (holdsJurisdiction : E → Prop)
    (rank : E → Nat)
    (first : holdsJurisdiction ordinary)
    (second : holdsJurisdiction superior)
    (ordered : rank ordinary < rank superior)
    : (holdsJurisdiction ordinary ∧ holdsJurisdiction superior) ∧ rank ordinary ≠ rank superior := ⟨⟨first, second⟩, Nat.ne_of_lt ordered⟩

/-- ST Suppl. 8.5. Reporting a prior absolution (reply 4). -/
theorem reporting_an_authorized_absolution_can_fulfill_an_obligation_without_repeating_a_full_accusation
    (E : Type)
    (person : E)
    (disclosesPardon noKnownMortal mustRepeatFullAccount : E → Prop)
    (report : disclosesPardon person)
    (conscience : noKnownMortal person)
    (trust : ∀ x, disclosesPardon x → noKnownMortal x → ¬ mustRepeatFullAccount x)
    : ¬ mustRepeatFullAccount person := trust person report conscience

end Aquinas.Supplement
