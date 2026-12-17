import Scholasticism.Aquinas.SupplementErrorAndIdentity

namespace Aquinas.Supplement

/-- ST Suppl. 52.1. An existing marriage between enslaved persons (objection 1). -/
theorem a_marriage_between_enslaved_persons_disproves_status_as_an_unconditional_bar
    (E : Type)
    (pair : E)
    (includesEnslavedPerson validMarriage : E → Prop)
    (historicalCase : includesEnslavedPerson pair ∧ validMarriage pair)
    : ¬ (∀ x, includesEnslavedPerson x → ¬ validMarriage x) := fun h => h pair historicalCase.1 historicalCase.2

/-- ST Suppl. 52.1. Gregory and Genesis on human dominion (objection 2). -/
theorem the_argument_from_natural_freedom_needs_a_principle_excluding_every_obstacle_contrary_to_natures_primary_intention
    (E : Type)
    (servitude : E)
    (contraryToPrimaryNature obstructsNaturalGood : E → Prop)
    (gregory : contraryToPrimaryNature servitude)
    (exclusivity : ∀ x, contraryToPrimaryNature x → ¬ obstructsNaturalGood x)
    : ¬ obstructsNaturalGood servitude := exclusivity servitude gregory

/-- ST Suppl. 52.1. Natural and positive law (objection 3). -/
theorem denial_of_a_natural_basis_excludes_a_positive_rule_only_if_specification_must_reproduce_a_preexisting_determinate_rule
    (E : Type)
    (servitudeRule : E)
    (naturallySpecified positivelySpecified recognizedBar : E → Prop)
    (naturalEquality : ¬ naturallySpecified servitudeRule)
    (allegedDerivation : ∀ x, positivelySpecified x → naturallySpecified x)
    (exhaustive : ∀ x, recognizedBar x → naturallySpecified x ∨ positivelySpecified x)
    : ¬ recognizedBar servitudeRule := fun h => (exhaustive servitudeRule h).elim naturalEquality (fun hp => naturalEquality (allegedDerivation servitudeRule hp))

/-- ST Suppl. 52.1. The effect of disclosure (objection 4). -/
theorem an_impediment_affected_by_disclosure_is_unlike_an_impediment_that_operates_independently_of_both_parties_knowledge
    (E : Type)
    (servitude kinship : E)
    (barsWhenKnown barsWhenUnknown : E → Prop)
    (conditions : ¬ barsWhenKnown servitude ∧ barsWhenUnknown servitude)
    (differentRule : barsWhenKnown kinship)
    : ¬ (∀ x, barsWhenUnknown x → barsWhenKnown x) ∧ barsWhenKnown kinship := ⟨fun h => conditions.1 (h servitude conditions.2), differentRule⟩

/-- ST Suppl. 52.1. Mistaking a free person for someone enslaved (objection 5). -/
theorem a_mistake_in_either_direction_has_equal_effect_only_if_the_underlying_capacity_is_symmetric
    (E : Type)
    (unknownFreedom unknownServitude : E)
    (isStatusMistake bars : E → Prop)
    (sharedKind : isStatusMistake unknownFreedom ∧ isStatusMistake unknownServitude)
    (freedom : ¬ bars unknownFreedom)
    (symmetry : ∀ x y, isStatusMistake x → isStatusMistake y → (bars x ↔ bars y))
    : ¬ bars unknownServitude := fun h => freedom ((symmetry unknownFreedom unknownServitude sharedKind.1 sharedKind.2).mpr h)

/-- ST Suppl. 52.1. A comparison with illness (objection 6). -/
theorem greater_burden_would_imply_greater_legal_force_only_if_the_impediment_were_measured_by_the_weight_of_secondary_effects
    (E : Type)
    (illness servitude : E)
    (hardship : E → Nat)
    (bars : E → Prop)
    (comparison : hardship servitude < hardship illness)
    (illnessCase : ¬ bars illness)
    (monotonicity : ∀ x y, hardship x < hardship y → bars x → bars y)
    : ¬ bars servitude := fun h => illnessCase (monotonicity servitude illness comparison h)

/-- ST Suppl. 52.1. A decretal about marriages of enslaved persons (contrary argument 1). -/
theorem the_decretal_assigns_this_effect_to_a_mistake_of_condition_at_the_time_of_contract
    (E : Type)
    (caseAtIssue : E)
    (mistakenCondition preventsContract defeatsApparentBond : E → Prop)
    (caseOfMistake : mistakenCondition caseAtIssue)
    (decretal : ∀ x, mistakenCondition x → preventsContract x ∧ defeatsApparentBond x)
    : preventsContract caseAtIssue ∧ defeatsApparentBond caseAtIssue := decretal caseAtIssue caseOfMistake

/-- ST Suppl. 52.1. Goods sought and conditions avoided (contrary argument 2). -/
theorem the_contrary_moves_from_marriages_intrinsic_good_and_servitudes_disvalue_to_an_opposition_relevant_to_contracting
    (E : Type)
    (marriage servitude : E)
    (intrinsicallyDesired intrinsicallyAvoided opposedToContract : E → Prop)
    (honor : intrinsicallyDesired marriage)
    (disvalue : intrinsicallyAvoided servitude)
    (comparison : intrinsicallyDesired marriage → intrinsicallyAvoided servitude → opposedToContract servitude)
    : opposedToContract servitude := comparison honor disvalue

def barredByMistakeOfServileCondition (otherEnslaved selfFree statusKnown : Bool) : Bool :=
  otherEnslaved && selfFree && !statusKnown

theorem the_authors_error_of_servile_condition_requires_an_uninformed_free_spouse_and_an_actual_restriction
    (otherEnslaved selfFree statusKnown : Bool) :
    barredByMistakeOfServileCondition otherEnslaved selfFree statusKnown = true ↔
      otherEnslaved = true ∧ selfFree = true ∧ statusKnown = false := by
  cases otherEnslaved <;> cases selfFree <;> cases statusKnown <;> decide

/-- ST Suppl. 52.1. What the author calls a secondary intention of nature (reply 2). -/
theorem opposition_to_a_primary_end_can_coexist_with_an_effect_under_conditions_of_loss
    (E : Type)
    (caseAtIssue : E)
    (againstPrimaryEnd followsUnderLoss obstructsAnotherGood : E → Prop)
    (distinctOrders : againstPrimaryEnd caseAtIssue ∧ followsUnderLoss caseAtIssue)
    (causalEffect : ∀ x, followsUnderLoss x → obstructsAnotherGood x)
    : againstPrimaryEnd caseAtIssue ∧ obstructsAnotherGood caseAtIssue := ⟨distinctOrders.1, causalEffect caseAtIssue distinctOrders.2⟩

/-- ST Suppl. 52.1. A general norm and the historical penalty (reply 3). -/
theorem a_general_rule_against_punishment_without_fault_can_be_distinguished_from_a_particular_penalty_fixed_by_positive_law
    (E F : Type)
    (statusPenalty : E)
    (norm : F)
    (specifies : E → F → Prop)
    (determinedByNature determinedByLaw : E → Prop)
    (historicalSpecification : specifies statusPenalty norm ∧ determinedByLaw statusPenalty)
    (generalRatherThanParticular : ¬ determinedByNature statusPenalty)
    : (∃ x, specifies x norm ∧ determinedByLaw x ∧ ¬ determinedByNature x) := ⟨statusPenalty, historicalSpecification.1, historicalSpecification.2, generalRatherThanParticular⟩

/-- ST Suppl. 52.1. Independent bars and release of what is owed (reply 4). -/
theorem a_waivable_claim_can_respond_to_disclosure_differently_from_a_prohibition_set_by_law
    (E : Type)
    (legalBar waivableGround : E)
    (barsWhenKnown barsWhenUnknown : E → Prop)
    (legal : barsWhenKnown legalBar ∧ barsWhenUnknown legalBar)
    (waivable : ¬ barsWhenKnown waivableGround ∧ barsWhenUnknown waivableGround)
    : ∃ x y, barsWhenUnknown x ∧ barsWhenUnknown y ∧ barsWhenKnown x ∧ ¬ barsWhenKnown y := ⟨legalBar, waivableGround, legal.2, waivable.2, legal.1, waivable.1⟩

/-- ST Suppl. 52.1. The asymmetry of the mistake (reply 5). -/
theorem mistaking_a_free_person_for_an_enslaved_one_introduces_no_actual_lack_of_available_power_on_the_ground_discussed
    (E : Type)
    (other : E)
    (free restrictsAvailablePower barsForRestrictedPower : E → Prop)
    (actual : free other)
    (freeCapacity : ∀ x, free x → ¬ restrictsAvailablePower x)
    (needsRestriction : ∀ x, barsForRestrictedPower x → restrictsAvailablePower x)
    : ¬ barsForRestrictedPower other := fun h => freeCapacity other actual (needsRestriction other h)

/-- ST Suppl. 52.1. The primary act and secondary burdens (reply 6). -/
theorem a_burden_on_secondary_effects_can_exist_without_impairing_the_primary_capacity_used_in_this_historical_test
    (E : Type)
    (illness : E)
    (burdensSecondaryEffects impairsPrimaryAct barsByPrimaryAct : E → Prop)
    (historicalExample : burdensSecondaryEffects illness ∧ ¬ impairsPrimaryAct illness)
    (requirement : ∀ x, barsByPrimaryAct x → impairsPrimaryAct x)
    : burdensSecondaryEffects illness ∧ ¬ barsByPrimaryAct illness := ⟨historicalExample.1, fun h => historicalExample.2 (requirement illness h)⟩

/-- ST Suppl. 52.2. The scope of the property analogy (objection 1). -/
theorem an_enslavers_permission_would_be_necessary_if_the_relevant_personal_capacity_were_wholly_anothers_property
    (E : Type)
    (person : E)
    (whollyControlled needsEnslaversConsent : E → Prop)
    (propertyPremise : whollyControlled person)
    (transferRule : ∀ x, whollyControlled x → needsEnslaversConsent x)
    : needsEnslaversConsent person := transferRule person propertyPremise

/-- ST Suppl. 52.2. An order to refrain from marriage (objection 2). -/
theorem a_command_to_abstain_would_bind_only_if_it_fell_within_the_commands_to_which_obedience_is_owed
    (E : Type)
    (prohibition : E)
    (withinAuthority mustObey : E → Prop)
    (disputedJurisdiction : withinAuthority prohibition)
    (duty : ∀ x, withinAuthority x → mustObey x)
    : mustObey prohibition := duty prohibition disputedJurisdiction

/-- ST Suppl. 52.2. Two competing claims on the same time (objection 3). -/
theorem two_simultaneous_demands_that_cannot_both_be_met_do_not_establish_which_one_has_priority_without_a_further_priority_rule
    (E : Type)
    (moment : E)
    (bothDemanded canDoBoth mustDeclineNewObligation : E → Prop)
    (conflict : bothDemanded moment ∧ ¬ canDoBoth moment)
    (claimedPriority : ∀ t, bothDemanded t → ¬ canDoBoth t → mustDeclineNewObligation t)
    : mustDeclineNewObligation moment := claimedPriority moment conflict.1 conflict.2

/-- ST Suppl. 52.2. Risk of forced separation (objection 4). -/
theorem forced_geographical_separation_would_establish_dissolution_only_if_an_obstacle_to_cohabitation_necessarily_ended_the_bond
    (E : Type)
    (household : E)
    (cannotFollow bondDissolved : E → Prop)
    (distance : cannotFollow household)
    (allegedConsequence : ∀ x, cannotFollow x → bondDissolved x)
    : bondDissolved household := allegedConsequence household distance

/-- ST Suppl. 52.2. The comparison with religious profession and orders (objection 5). -/
theorem the_requirement_of_permission_for_religious_office_transfers_only_if_it_tracks_the_rank_of_the_good_alone
    (E : Type)
    (religiousOffice marriage : E)
    (rank : E → Nat)
    (requiresPermission : E → Prop)
    (ranking : rank marriage < rank religiousOffice)
    (prior : requiresPermission religiousOffice)
    (transfer : ∀ x y, rank x < rank y → requiresPermission y → requiresPermission x)
    : requiresPermission marriage := transfer marriage religiousOffice ranking prior

/-- ST Suppl. 52.2. Galatians on common standing in Christ (contrary argument 1). -/
theorem under_the_galatians_reading_servile_and_free_status_do_not_differentiate_the_liberty_to_marry_in_christ
    (E : Type)
    (freePerson enslavedPerson : E)
    (inChrist freeToMarry : E → Prop)
    (baptized : inChrist freePerson ∧ inChrist enslavedPerson)
    (paul : ∀ x y, inChrist x → inChrist y → (freeToMarry x ↔ freeToMarry y))
    (possession : freeToMarry freePerson)
    : freeToMarry enslavedPerson := (paul freePerson enslavedPerson baptized.1 baptized.2).mp possession

/-- ST Suppl. 52.2. The limits of positive law (contrary argument 2). -/
theorem a_positive_rule_cannot_cancel_a_liberty_reserved_by_natural_or_divine_law_under_the_hierarchy_asserted_here
    (E : Type)
    (marriage : E)
    (reservedByHigherLaw canceledByPositiveLaw : E → Prop)
    (taughtLiberty : reservedByHigherLaw marriage)
    (hierarchy : ∀ x, reservedByHigherLaw x → ¬ canceledByPositiveLaw x)
    : ¬ canceledByPositiveLaw marriage := hierarchy marriage taughtLiberty

/-- ST Suppl. 52.2. The sphere of natural acts (reply 1). -/
theorem equality_respecting_natural_acts_can_limit_control_over_other_work_in_the_historical_system
    (E : Type)
    (marriage otherWork : E)
    (concernsNature withinMastersControl : E → Prop)
    (reserve : concernsNature marriage)
    (limit : ∀ x, concernsNature x → ¬ withinMastersControl x)
    (assignedWork : withinMastersControl otherWork)
    : ¬ withinMastersControl marriage ∧ withinMastersControl otherWork := ⟨limit marriage reserve, assignedWork⟩

/-- ST Suppl. 52.2. The limit on obedience (reply 2). -/
theorem a_prohibition_outside_the_enslavers_lawful_power_does_not_create_an_obligation_to_abstain
    (E : Type)
    (command : E)
    (lawful binding : E → Prop)
    (personalLiberty : ¬ lawful command)
    (limitsOfObedience : ∀ x, binding x → lawful x)
    : ¬ binding command := fun h => personalLiberty (limitsOfObedience command h)

/-- ST Suppl. 52.2. Conflicting demands and their circumstances (reply 3). -/
theorem consent_to_the_marriage_can_change_the_initial_priority_rule_without_settling_every_particular_conflict
    (E : Type)
    (permitted unapproved : E)
    (permission incompatible spouseInitiallyPrior serviceInitiallyPrior : E → Prop)
    (differentCases : permission permitted ∧ ¬ permission unapproved)
    (conflict : incompatible permitted ∧ incompatible unapproved)
    (assentRule : ∀ x, permission x → incompatible x → spouseInitiallyPrior x)
    (absenceRule : ∀ x, ¬ permission x → incompatible x → serviceInitiallyPrior x)
    : spouseInitiallyPrior permitted ∧ serviceInitiallyPrior unapproved := ⟨assentRule permitted differentCases.1 conflict.1, absenceRule unapproved differentCases.2 conflict.2⟩

/-- ST Suppl. 52.2. A forced move which burdens the spouses (reply 4). -/
theorem the_power_of_sale_recounted_by_the_text_is_constrained_by_the_hardship_imposed_on_a_marriage
    (E : Type)
    (proposedTransfer alternative : E)
    (worsensMarriage fairPrice permitted : E → Prop)
    (hardship : worsensMarriage proposedTransfer)
    (alternativeMarket : fairPrice alternative ∧ ¬ worsensMarriage alternative)
    (limit : ∀ x, worsensMarriage x → ¬ permitted x)
    : ¬ permitted proposedTransfer ∧ (∃ x, fairPrice x ∧ ¬ worsensMarriage x) := ⟨limit proposedTransfer hardship, ⟨alternative, alternativeMarket⟩⟩

/-- ST Suppl. 52.2. The time and kind of the undertaking (reply 5). -/
theorem permanent_official_service_and_occasional_natural_obligations_do_not_have_the_same_pattern_of_demands
    (E : Type)
    (profession marriage : E)
    (demandsAllTime pertainsToNaturalActs : E → Prop)
    (religiousOffice : demandsAllTime profession ∧ ¬ pertainsToNaturalActs profession)
    (maritalOffice : ¬ demandsAllTime marriage ∧ pertainsToNaturalActs marriage)
    : (∃ x, demandsAllTime x ∧ ¬ pertainsToNaturalActs x) ∧ (∃ x, ¬ demandsAllTime x ∧ pertainsToNaturalActs x) := ⟨⟨profession, religiousOffice⟩, ⟨marriage, maritalOffice⟩⟩

end Aquinas.Supplement
