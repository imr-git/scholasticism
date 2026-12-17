import Scholasticism.Aquinas.SupplementAssociationAndObligation

namespace Aquinas.Supplement

/-- ST Suppl. 24.1. The relative weight of two bonds (objection 1). -/
theorem a_stronger_bond_would_entail_the_power_to_release_a_lesser_one_only_if_the_forums_were_nested
    (E F : Type)
    (priest : E)
    (fault censure : F)
    (stronger : F → F → Prop)
    (mayRelease : E → F → Prop)
    (greater : stronger fault censure)
    (power : mayRelease priest fault)
    (proposedRule : ∀ x y z, stronger y z → mayRelease x y → mayRelease x z)
    : mayRelease priest censure := proposedRule priest fault censure greater power

/-- ST Suppl. 24.1. The removal of a cause (objection 2). -/
theorem a_past_fault_as_occasional_cause_of_a_sentence_need_not_be_its_continuing_condition
    (E : Type)
    (person : E)
    (pardonedFault remainsUnderSentence : E → Prop)
    (pardoned : pardonedFault person)
    (judicialContinuance : remainsUnderSentence person)
    : ¬ (∀ x, pardonedFault x → ¬ remainsUnderSentence x) := fun h => h person pardoned judicialContinuance

/-- ST Suppl. 24.1. The authority that imposes the sentence (contrary argument 1). -/
theorem a_judicial_release_requiring_the_power_of_imposition_is_unavailable_to_an_official_without_that_power
    (E F : Type)
    (ordinary : E)
    (sentence : F)
    (canImpose canJudiciallyLift : E → F → Prop)
    (limit : ¬ canImpose ordinary sentence)
    (sameJurisdiction : ∀ x p, canJudiciallyLift x p → canImpose x p)
    : ¬ canJudiciallyLift ordinary sentence := fun h => limit (sameJurisdiction ordinary sentence h)

/-- ST Suppl. 24.1. Absolute and qualified comparisons (reply 1). -/
theorem the_external_bond_adds_a_condition_absent_from_release_of_guilt_considered_in_itself
    (E : Type)
    (comparativeCase : E)
    (canAbsolveGuilt hasExternalJurisdiction canLiftPublicCensure : E → Prop)
    (conscience : canAbsolveGuilt comparativeCase)
    (courtAbsent : ¬ hasExternalJurisdiction comparativeCase)
    (publicNature : ∀ x, canLiftPublicCensure x → hasExternalJurisdiction x)
    : canAbsolveGuilt comparativeCase ∧ ¬ canLiftPublicCensure comparativeCase := ⟨conscience, fun h => courtAbsent (publicNature comparativeCase h)⟩

/-- ST Suppl. 24.1. The order of the two releases (reply 2). -/
theorem the_prior_removal_of_major_censure_is_a_condition_on_the_sacramental_act_in_the_case_under_discussion
    (E : Type)
    (person : E)
    (stillExcluded canReceiveSacramentalAbsolution : E → Prop)
    (censurePersists : stillExcluded person)
    (accessRule : ∀ x, canReceiveSacramentalAbsolution x → ¬ stillExcluded x)
    : ¬ canReceiveSacramentalAbsolution person := fun h => accessRule person h censurePersists

/-- ST Suppl. 24.2. Does every spiritual benefit depend on consent? (objection 1). -/
theorem classifying_release_as_a_spiritual_benefit_precludes_unwilling_release_only_under_a_rule_for_every_spiritual_good
    (E : Type)
    (release : E)
    (spiritual mayOccurWithoutConsent : E → Prop)
    (benefit : spiritual release)
    (universalRule : ∀ x, spiritual x → ¬ mayOccurWithoutConsent x)
    : ¬ mayOccurWithoutConsent release := universalRule release benefit

/-- ST Suppl. 24.2. The persistence of contempt (objection 2). -/
theorem continued_contumacy_would_bar_release_only_if_its_absence_were_always_necessary
    (E : Type)
    (person : E)
    (stillContumacious mayBeReleased : E → Prop)
    (obstinacy : stillContumacious person)
    (assumedNecessity : ∀ x, mayBeReleased x → ¬ stillContumacious x)
    : ¬ mayBeReleased person := fun h => assumedNecessity person h obstinacy

/-- ST Suppl. 24.2. Removing what came from outside (contrary argument 1). -/
theorem an_externally_imposed_penalty_can_be_removed_without_the_same_voluntary_act_needed_for_pardon_of_fault
    (E : Type)
    (sentence : E)
    (imposedFromOutside externallyRemovable : E → Prop)
    (imposition : imposedFromOutside sentence)
    (analogy : ∀ x, imposedFromOutside x → externallyRemovable x)
    : externallyRemovable sentence := analogy sentence imposition

/-- ST Suppl. 24.2. Virtue, knowledge and willing (reply 1). -/
theorem knowledge_lost_in_illness_counters_a_universal_rule_of_involuntary_indefeasibility_for_spiritual_goods
    (E : Type)
    (knowledge : E)
    (spiritual lostWithoutConsent : E → Prop)
    (intellectual : spiritual knowledge)
    (illness : lostWithoutConsent knowledge)
    : ¬ (∀ x, spiritual x → ¬ lostWithoutConsent x) := fun h => h knowledge intellectual illness

/-- ST Suppl. 24.2. The purpose of the penalty after imposition (reply 2). -/
theorem a_change_in_the_remedial_judgment_can_warrant_release_even_when_contumacy_remains
    (E : Type)
    (caseAtIssue : E)
    (obstinate releasePromotesRecovery mayRelease : E → Prop)
    (state : obstinate caseAtIssue)
    (benefit : releasePromotesRecovery caseAtIssue)
    (medicine : ∀ x, releasePromotesRecovery x → mayRelease x)
    : obstinate caseAtIssue ∧ mayRelease caseAtIssue := ⟨state, medicine caseAtIssue benefit⟩

/-- ST Suppl. 24.3. A comparison with forgiveness of several faults (objection 1). -/
theorem the_link_between_remissions_of_fault_transfers_to_legal_sentences_only_if_the_sentences_share_the_same_common_ground
    (E : Type)
    (first second : E)
    (lifted : E → Prop)
    (sharesGround : E → E → Prop)
    (firstLifted : lifted first)
    (proposedUnity : sharesGround first second)
    (commonRemoval : ∀ x y, sharesGround x y → lifted x → lifted y)
    : lifted second := commonRemoval first second proposedUnity firstLifted

/-- ST Suppl. 24.3. The location of absolution (objection 2). -/
theorem release_from_one_sentence_would_require_complete_communion_only_if_no_release_could_be_partial
    (E : Type)
    (person : E)
    (stillOutside releasedFromOne : E → Prop)
    (remainingSentence : stillOutside person)
    (indivisibility : ∀ x, releasedFromOne x → ¬ stillOutside x)
    : ¬ releasedFromOne person := fun h => indivisibility person h remainingSentence

/-- ST Suppl. 24.3. Two penalties and one remission (contrary argument 1). -/
theorem two_independent_penalties_allow_a_release_limited_to_one_of_them
    (E : Type)
    (first second : E)
    (lifted remainsBound : E → Prop)
    (firstRemoved : lifted first)
    (secondNotRemoved : ¬ lifted second)
    (effect : ∀ x, ¬ lifted x → remainsBound x)
    : lifted first ∧ remainsBound second := remission_of_one_independent_censure_need_not_remove_another E first second lifted remainsBound firstRemoved secondNotRemoved effect

/-- ST Suppl. 24.3. A common aversion and independent censures (reply 1). -/
theorem a_common_condition_for_two_pardons_does_not_make_two_independent_disciplinary_releases_equivalent
    (E : Type)
    (person : E)
    (restored pardonFirst pardonSecond firstCensureLifted secondCensureLifted : E → Prop)
    (firstGround : pardonFirst person ↔ restored person)
    (secondGround : pardonSecond person ↔ restored person)
    (separateSentences : firstCensureLifted person ∧ ¬ secondCensureLifted person)
    : (pardonFirst person ↔ pardonSecond person) ∧ ¬ (firstCensureLifted person ↔ secondCensureLifted person) := ⟨firstGround.trans secondGround.symm, fun h => separateSentences.2 (h.mp separateSentences.1)⟩

/-- ST Suppl. 24.3. An exclusion predicated of several causes (reply 2). -/
theorem removing_one_of_two_existing_grounds_does_not_remove_every_ground_of_exclusion
    (E : Type)
    (discharged outstanding : E)
    (stillGround : E → Prop)
    (first : ¬ stillGround discharged)
    (second : stillGround outstanding)
    : (∃ x, ¬ stillGround x) ∧ ¬ (∀ x, ¬ stillGround x) := ⟨⟨discharged, first⟩, fun h => h outstanding second⟩

/-- The three routes of release distinguished by the medieval text in Suppl. 24.1. -/
inductive HistoricalGroundOfCensure where
  | minor | judicial | imposedByLaw
  deriving DecidableEq

structure HistoricalReleaseCase where
  ground : HistoricalGroundOfCensure
  canPardonParticipation : Bool
  sentencingJudgeOrSuperior : Bool
  ordinaryAuthorityByLaw : Bool
  reservationApplies : Bool
  hasReservedAuthority : Bool

def HistoricalReleaseCase.ordinaryRelease (c : HistoricalReleaseCase) : Bool :=
  match c.ground with
  | .minor => c.canPardonParticipation
  | .judicial => c.sentencingJudgeOrSuperior
  | .imposedByLaw =>
      if c.reservationApplies then c.hasReservedAuthority else c.ordinaryAuthorityByLaw

/-- ST Suppl. 24.1, main answer. An enforceable reservation limits a legal censure
    without changing who can lift a sentence imposed by the judge. -/
theorem a_reservation_has_different_consequences_for_judicial_and_statutory_censures
    (c : HistoricalReleaseCase)
    (judge : c.sentencingJudgeOrSuperior = true)
    (reserved : c.reservationApplies = true)
    (withoutReservePower : c.hasReservedAuthority = false) :
    ({c with ground := .judicial}).ordinaryRelease = true ∧
    ({c with ground := .imposedByLaw}).ordinaryRelease = false := by
  simp [HistoricalReleaseCase.ordinaryRelease, judge, reserved, withoutReservePower]

end Aquinas.Supplement
