import Scholasticism.Aquinas.SupplementPaulinePrivilegeAndBond

namespace Aquinas.Supplement

/-- ST Suppl. 60.1. The missing premise in an appeal to Mosaic law (objection 1). -/
theorem a_law_assigning_a_penalty_does_not_make_a_private_person_its_authorized_executor
    (E : Type)
    (husband : E)
    (authorizedOfficial justifiedExecution : E → Prop)
    (privatePerson : ¬ authorizedOfficial husband)
    (requiredOffice : ∀ x, justifiedExecution x → authorizedOfficial x)
    : ¬ justifiedExecution husband := fun h => privatePerson (requiredOffice husband h)

/-- ST Suppl. 60.1. An alleged legal delegation (objection 2). -/
theorem a_claim_of_delegation_supports_authority_only_if_the_law_really_assigned_an_office
    (E : Type)
    (spouse : E)
    (formalCommission holdsOffice : E → Prop)
    (claimedDelegation : formalCommission spouse)
    (officeRule : ∀ x, formalCommission x → holdsOffice x)
    : holdsOffice spouse := officeRule spouse claimedDelegation

/-- ST Suppl. 60.1. Immunity from one penalty and permission (objection 3). -/
theorem absence_of_one_ecclesiastical_penalty_cannot_alone_ground_a_moral_permission
    (E : Type)
    (act : E)
    (excludedPenalty morallyPermitted : E → Prop)
    (penaltyAbsent : excludedPenalty act)
    (stillWrong : ¬ morallyPermitted act)
    : ¬ (∀ x, excludedPenalty x → morallyPermitted x) := fun h => stillWrong (h act penaltyAbsent)

/-- ST Suppl. 60.1. The limits of the correction argument (objection 4). -/
theorem a_responsibility_to_correct_implies_no_authority_beyond_what_is_needed_for_correction
    (E : Type)
    (penalty : E)
    (allowsAmendment withinCorrectiveOffice : E → Prop)
    (precludesAmendment : ¬ allowsAmendment penalty)
    (scope : ∀ p, withinCorrectiveOffice p → allowsAmendment p)
    : ¬ withinCorrectiveOffice penalty := fun h => precludesAmendment (scope penalty h)

/-- ST Suppl. 60.1. Lombard on the spiritual sword (contrary argument 1). -/
theorem lack_of_temporal_penal_jurisdiction_in_an_ecclesial_office_precludes_deriving_that_jurisdiction_from_membership
    (E : Type)
    (ecclesialMember : E)
    (membership temporalAuthority : E → Prop)
    (caseAtIssue : membership ecclesialMember ∧ ¬ temporalAuthority ecclesialMember)
    : ¬ (∀ x, membership x → temporalAuthority x) := fun h => caseAtIssue.2 (h ecclesialMember caseAtIssue.1)

/-- ST Suppl. 60.1. The parity argument (contrary argument 2). -/
theorem equal_standing_in_marriage_and_absence_of_authority_in_one_spouse_exclude_a_private_power_in_the_other_on_the_same_ground
    (E : Type)
    (husband wife : E)
    (privatelyAuthorized : E → Prop)
    (wifeCase : ¬ privatelyAuthorized wife)
    (parity : privatelyAuthorized husband ↔ privatelyAuthorized wife)
    : ¬ privatelyAuthorized husband := fun h => wifeCase (parity.mp h)

/-- ST Suppl. 60.1. The distinction between accuser and judge (reply 1). -/
theorem a_private_spouse_without_judicial_office_cannot_act_as_the_other_spouses_penal_judge
    (E : Type)
    (spouse : E)
    (judicialOffice mayExecuteSentence : E → Prop)
    (noOffice : ¬ judicialOffice spouse)
    (allocation : ∀ x, mayExecuteSentence x → judicialOffice x)
    : ¬ mayExecuteSentence spouse := fun h => noOffice (allocation spouse h)

/-- ST Suppl. 60.1. Nonpunishment and commission (reply 2). -/
theorem nonimposition_of_a_penalty_is_logically_distinct_from_a_public_commission_to_act
    (E : Type)
    (historicalCase : E)
    (sanctionWithheld commissioned : E → Prop)
    (distinction : sanctionWithheld historicalCase ∧ ¬ commissioned historicalCase)
    : ¬ (∀ x, sanctionWithheld x → commissioned x) := fun h => distinction.2 (h historicalCase distinction.1)

/-- ST Suppl. 60.1. The limited effect of a particular penalty (reply 3). -/
theorem freedom_from_excommunication_cannot_establish_freedom_from_every_form_of_blame
    (E : Type)
    (act : E)
    (subjectToExcommunication blameworthy : E → Prop)
    (comparison : ¬ subjectToExcommunication act ∧ blameworthy act)
    : ¬ (∀ x, ¬ subjectToExcommunication x → ¬ blameworthy x) := fun h => h act comparison.1 comparison.2

/-- ST Suppl. 60.1. Domestic and public jurisdiction (reply 4). -/
theorem a_household_office_limited_to_amendment_can_never_authorize_killing
    (E : Type)
    (penalty : E)
    (householdCompetence permitsFutureAmendment : E → Prop)
    (lethal : ¬ permitsFutureAmendment penalty)
    (restorativeLimit : ∀ p, householdCompetence p → permitsFutureAmendment p)
    : ¬ householdCompetence penalty := fun h => lethal (restorativeLimit penalty h)

/-- ST Suppl. 60.2. The objector’s proposed scale of directness (objection 1). -/
theorem a_comparison_with_adultery_does_not_obtain_the_same_penalty_without_a_uniform_rule_of_proportionality
    (E : Type)
    (homicide adultery : E)
    (directness : E → Nat)
    (impedesRemarriage : E → Prop)
    (objectorsRank : directness homicide < directness adultery)
    (allegedOtherCase : ¬ impedesRemarriage adultery)
    (monotonicity : ∀ x y, directness x < directness y → impedesRemarriage x → impedesRemarriage y)
    : ¬ impedesRemarriage homicide := fun h => allegedOtherCase (monotonicity homicide adultery objectorsRank h)

/-- ST Suppl. 60.2. Comparative gravity and the design of a statute (objection 2). -/
theorem the_objection_from_matricide_requires_the_statutory_consequence_to_track_only_absolute_gravity
    (E : Type)
    (matricide spousalHomicide : E)
    (gravity : E → Nat)
    (penalBar : E → Prop)
    (rank : gravity spousalHomicide < gravity matricide)
    (counterexample : ¬ penalBar matricide)
    (monotone : ∀ x y, gravity x < gravity y → penalBar x → penalBar y)
    : ¬ penalBar spousalHomicide := fun h => counterexample (monotone spousalHomicide matricide rank h)

/-- ST Suppl. 60.2. The offense against a particular marriage (objection 3). -/
theorem a_comparison_of_two_crimes_by_gravity_is_incomplete_if_the_statute_depends_on_the_perpetrators_own_marital_bond
    (E : Type)
    (ownBond otherBond : E)
    (gravity : E → Nat)
    (carriesBar : E → Prop)
    (rank : gravity ownBond < gravity otherBond)
    (otherCase : ¬ carriesBar otherBond)
    (proposed : ∀ x y, gravity x < gravity y → carriesBar x → carriesBar y)
    : ¬ carriesBar ownBond := fun h => otherCase (proposed ownBond otherBond rank h)

/-- ST Suppl. 60.2. What forgiveness removes (objection 4). -/
theorem pardon_of_guilt_ends_a_penalty_only_if_the_penalty_requires_continuing_guilt
    (E : Type)
    (offender : E)
    (guiltRemains penalBarRemains : E → Prop)
    (afterPenance : ¬ guiltRemains offender)
    (assumedDependence : ∀ x, penalBarRemains x → guiltRemains x)
    : ¬ penalBarRemains offender := fun h => afterPenance (assumedDependence offender h)

/-- ST Suppl. 60.2. The canon reported under Nicholas (contrary argument 1). -/
theorem the_canon_reported_by_lombard_couples_an_obligation_of_penance_with_a_marriage_prohibition
    (E : Type)
    (person : E)
    (guiltyOfSpousalHomicide mustDoPenance prohibitedMarriage : E → Prop)
    (caseAtIssue : guiltyOfSpousalHomicide person)
    (canon : ∀ x, guiltyOfSpousalHomicide x → mustDoPenance x ∧ prohibitedMarriage x)
    : mustDoPenance person ∧ prohibitedMarriage person := canon person caseAtIssue

/-- ST Suppl. 60.2. The good offended and the proposed penalty (contrary argument 2). -/
theorem the_specific_penalty_follows_from_the_proposed_principle_that_a_sanction_corresponds_to_the_injured_good
    (E : Type)
    (offense : E)
    (directedAgainstMarriage marriageRestriction : E → Prop)
    (gravityOfOffense : directedAgainstMarriage offense)
    (proportionality : ∀ x, directedAgainstMarriage x → marriageRestriction x)
    : marriageRestriction offense := proportionality offense gravityOfOffense

/-- ST Suppl. 60.2. Two answers to the comparison with adultery (reply 1). -/
theorem the_sources_two_answers_distinguish_an_exception_to_the_generalization_and_an_offense_against_the_substance_of_the_bond
    (E : Type)
    (adulterousCase spousalHomicide : E)
    (adultery canBeDiriment affectsSubstance : E → Prop)
    (exceptionCase : adultery adulterousCase ∧ canBeDiriment adulterousCase)
    (substantive : affectsSubstance spousalHomicide)
    (affectsFidelityInstead : ¬ affectsSubstance adulterousCase)
    : ¬ (∀ x, adultery x → ¬ canBeDiriment x) ∧ (∃ x y, affectsSubstance x ∧ ¬ affectsSubstance y) := ⟨fun h => h adulterousCase exceptionCase.1 exceptionCase.2, ⟨spousalHomicide, adulterousCase, substantive, affectsFidelityInstead⟩⟩

/-- ST Suppl. 60.2. The purpose ascribed to the statute (reply 2). -/
theorem different_deterrent_priorities_can_support_a_marriage_restriction_without_ranking_the_offense_above_every_other_homicide
    (E : Type)
    (one other : E)
    (gravity inclinationToAct : E → Nat)
    (absoluteRank : gravity one < gravity other)
    (legislativeConcern : inclinationToAct other < inclinationToAct one)
    : ¬ (∀ x y, gravity x < gravity y → inclinationToAct x ≤ inclinationToAct y) := fun h => (Nat.not_le_of_gt legislativeConcern) (h one other absoluteRank)

/-- ST Suppl. 60.2. A relevant difference between the two cases (reply 3). -/
theorem the_specific_statutory_ground_is_an_offense_against_the_perpetrators_own_marriage
    (E : Type)
    (ownMarriage otherMarriage : E)
    (attacksOwnBond : E → Prop)
    (contrastInRelation : attacksOwnBond ownMarriage ∧ ¬ attacksOwnBond otherMarriage)
    : ownMarriage ≠ otherMarriage := fun h => contrastInRelation.2 (h ▸ contrastInRelation.1)

/-- ST Suppl. 60.2. Penance and loss of public standing (reply 4). -/
theorem restored_grace_does_not_entail_restoration_to_an_earlier_office_or_the_removal_of_every_temporal_consequence
    (E : Type)
    (penitent : E)
    (restoredGrace recoveredFormerDignity : E → Prop)
    (caseAtIssue : restoredGrace penitent ∧ ¬ recoveredFormerDignity penitent)
    : ¬ (∀ x, restoredGrace x → recoveredFormerDignity x) := fun h => caseAtIssue.2 (h penitent caseAtIssue.1)

end Aquinas.Supplement
