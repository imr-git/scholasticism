import Scholasticism.Aquinas.SupplementIteratedAffinity

namespace Aquinas.Supplement

/-- ST Suppl. 55.8. Strength and extension (objection 1). -/
theorem a_weaker_kind_of_relationship_has_a_shorter_degree_range_only_if_strength_controls_the_extent_of_the_prohibition
    (E : Type)
    (affinity blood : E)
    (strength reach : E → Nat)
    (weaker : strength affinity < strength blood)
    (transfer : ∀ x y, strength x < strength y → reach x < reach y)
    : reach affinity < reach blood := transfer affinity blood weaker

/-- ST Suppl. 55.8. The comparison with a deceased brother’s wife (objection 2). -/
theorem the_levirate_case_would_prove_a_general_difference_only_if_the_case_were_unqualified_and_the_later_law_repeated_it
    (E : Type)
    (widow sister : E)
    (oldPermission newPermission : E → Prop)
    (oldCase : oldPermission widow ∧ ¬ oldPermission sister)
    (unqualifiedTransfer : ∀ x, newPermission x ↔ oldPermission x)
    : newPermission widow ∧ ¬ newPermission sister := ⟨(unqualifiedTransfer widow).mpr oldCase.1, fun h => oldCase.2 ((unqualifiedTransfer sister).mp h)⟩

/-- ST Suppl. 55.8. Degrees inherited from the spouse’s kinship (contrary argument 1). -/
theorem one_identical_limit_yields_equivalent_assessments_when_the_affinal_degree_is_inherited_from_the_blood_degree
    (bloodDegree affinalDegree limit : Nat)
    (transfer : affinalDegree = bloodDegree)
    : affinalDegree ≤ limit ↔ bloodDegree ≤ limit := by rw [transfer]

/-- ST Suppl. 55.8. The degree and the kind compared (reply 1). -/
theorem a_difference_of_kind_can_coexist_with_the_same_degree
    (E : Type)
    (kin affine : E)
    (kind degree : E → Nat)
    (types : kind kin ≠ kind affine)
    (numbers : degree kin = degree affine)
    : (∃ x y, degree x = degree y ∧ kind x ≠ kind y) := ⟨kin, affine, numbers, types⟩

/-- ST Suppl. 55.8. The exceptional purpose of levirate marriage (reply 2). -/
theorem the_right_to_continue_a_deceased_brothers_line_does_not_extend_to_the_case_where_he_left_children
    (E : Type)
    (childless withChildren : E)
    (diedChildless allowedForLineage : E → Prop)
    (cases : diedChildless childless ∧ ¬ diedChildless withChildren)
    (levirateCondition : ∀ x, allowedForLineage x ↔ diedChildless x)
    : allowedForLineage childless ∧ ¬ allowedForLineage withChildren := ⟨(levirateCondition childless).mpr cases.1, fun h => cases.2 ((levirateCondition withChildren).mp h)⟩

/-- ST Suppl. 55.9. An initially unrecognized impediment (objection 1). -/
theorem an_ecclesial_celebration_would_establish_indissolubility_in_ignorance_only_if_every_human_judgment_in_it_were_correct
    (E : Type)
    (union : E)
    (celebrated joinedByGod maySeparate : E → Prop)
    (publicAct : celebrated union)
    (assumedInfallibility : ∀ x, celebrated x → joinedByGod x)
    (scripturalRule : ∀ x, joinedByGod x → ¬ maySeparate x)
    : ¬ maySeparate union := fun h => scripturalRule union (assumedInfallibility union publicAct) h

/-- ST Suppl. 55.9. Ownership by prescription (objection 2). -/
theorem the_property_analogy_applies_only_if_prescription_can_create_marital_capacity
    (E : Type)
    (longPossession longCohabitation : E)
    (prolonged validates : E → Prop)
    (civilExample : prolonged longPossession ∧ validates longPossession)
    (duration : prolonged longCohabitation)
    (analogy : ∀ x y, prolonged x → validates x → prolonged y → validates y)
    : validates longCohabitation := analogy longPossession longCohabitation civilExample.1 civilExample.2 duration

/-- ST Suppl. 55.9. Two brothers married to two sisters (objection 3). -/
theorem the_judgment_against_one_of_two_brothers_affects_the_other_only_if_similar_facts_automatically_transfer_a_judicial_decision
    (E : Type)
    (first second : E)
    (similarFacts : E → E → Prop)
    (separatedByJudgment : E → Prop)
    (parallelFamilies : similarFacts first second)
    (firstDecision : separatedByJudgment first)
    (transfer : ∀ x y, similarFacts x y → separatedByJudgment x → separatedByJudgment y)
    : separatedByJudgment second := transfer first second parallelFamilies firstDecision

/-- ST Suppl. 55.9. The proven antecedent obstacle (contrary argument 1). -/
theorem proof_of_an_antecedent_diriment_ground_can_trigger_the_historical_judgment_despite_an_apparent_marriage
    (E : Type)
    (union : E)
    (apparentlyContracted provedImpediment toBeSeparated : E → Prop)
    (appearance : apparentlyContracted union)
    (proof : provedImpediment union)
    (consequence : ∀ x, provedImpediment x → toBeSeparated x)
    : apparentlyContracted union ∧ toBeSeparated union := ⟨appearance, consequence union proof⟩

/-- ST Suppl. 55.9. A human mistake within an authoritative institution (reply 1). -/
theorem excuse_for_factual_ignorance_at_celebration_and_a_later_judgment_on_proof_of_the_impediment_are_compatible
    (E : Type)
    (early later : E)
    (unknowinglyErrs excused proved mustSeparate : E → Prop)
    (initial : unknowinglyErrs early)
    (subsequent : proved later)
    (excuse : ∀ t, unknowinglyErrs t → excused t)
    (decision : ∀ t, proved t → mustSeparate t)
    : excused early ∧ mustSeparate later := ⟨excuse early initial, decision later subsequent⟩

/-- ST Suppl. 55.9. The limit on prescription attributed to Innocent (reply 2). -/
theorem an_enduring_legal_defect_cannot_be_cured_by_duration_under_the_sources_restriction_on_prescription
    (E : Type)
    (union : E)
    (ongoingWrong establishedByPrescription : E → Prop)
    (persistent : ongoingWrong union)
    (restriction : ∀ x, establishedByPrescription x → ¬ ongoingWrong x)
    : ¬ establishedByPrescription union := fun h => restriction union h persistent

inductive EvidenceOfMaritalImpediment where | certain | opinion | neither
def historicalDirectionInConscience : EvidenceOfMaritalImpediment → Bool × Bool
  | .certain => (false, false)
  | .opinion => (false, true)
  | .neither => (true, true)
theorem certainty_opinion_and_absence_of_either_give_three_distinct_directions_in_the_authors_forum_of_conscience :
    historicalDirectionInConscience .certain = (false, false) ∧
    historicalDirectionInConscience .opinion = (false, true) ∧
    historicalDirectionInConscience .neither = (true, true) := ⟨rfl, rfl, rfl⟩

/-- ST Suppl. 55.10. The undertaking expected of a criminal accuser (objection 1). -/
theorem absence_of_an_undertaking_to_suffer_retaliation_excludes_an_accusation_only_if_every_accusation_is_personal_and_penal
    (E : Type)
    (proceeding : E)
    (penalUndertaking accusation : E → Prop)
    (noPenalty : ¬ penalUndertaking proceeding)
    (proposedDefinition : ∀ x, accusation x → penalUndertaking x)
    : ¬ accusation proceeding := fun h => noPenalty (proposedDefinition proceeding h)

/-- ST Suppl. 55.10. Who can speak to family descent? (objection 2). -/
theorem exclusion_of_an_outside_informant_disproves_the_label_of_accusation_only_if_every_accusation_must_hear_outsiders_unconditionally
    (E : Type)
    (proceeding : E)
    (outsidersUnconditionallyHeard accusation : E → Prop)
    (restricted : ¬ outsidersUnconditionallyHeard proceeding)
    (proposedRequirement : ∀ x, accusation x → outsidersUnconditionallyHeard x)
    : ¬ accusation proceeding := fun h => restricted (proposedRequirement proceeding h)

/-- ST Suppl. 55.10. The object must already exist (objection 3). -/
theorem the_absence_of_a_charge_before_marriage_transfers_only_if_increased_ease_of_separation_guarantees_an_accusation
    (E : Type)
    (betrothal marriage : E)
    (canAccuse : E → Prop)
    (onlyPromised : ¬ canAccuse betrothal)
    (comparison : canAccuse marriage → canAccuse betrothal)
    : ¬ canAccuse marriage := fun h => onlyPromised (comparison h)

/-- ST Suppl. 55.10. Silence during the original announcement (objection 4). -/
theorem delay_in_filing_would_disprove_the_use_of_accusation_only_if_delay_never_affected_who_may_be_heard
    (E : Type)
    (caseAtIssue : E)
    (barredForSilence accusation : E → Prop)
    (lateChallenge : barredForSilence caseAtIssue)
    (proposedRule : ∀ x, accusation x → ¬ barredForSilence x)
    : ¬ accusation caseAtIssue := fun h => proposedRule caseAtIssue h lateChallenge

/-- ST Suppl. 55.10. What can be challenged (contrary argument 1). -/
theorem a_proven_unlawful_union_falls_under_the_stated_principle_that_unlawful_acts_may_be_accused
    (E : Type)
    (union : E)
    (unlawful openToChallenge : E → Prop)
    (status : unlawful union)
    (principle : ∀ x, unlawful x → openToChallenge x)
    : openToChallenge union := principle union status

/-- ST Suppl. 55.10. The form and purpose of the challenge (reply 1). -/
theorem a_challenge_to_an_act_can_specify_the_person_the_marriage_and_the_alleged_ground_without_imposing_a_penal_pledge
    (E F G : Type)
    (claimant : E)
    (union : F)
    (obstacle : G)
    (identifies : E → F → G → Prop)
    (mustPledgePenalty : E → Prop)
    (particulars : identifies claimant union obstacle)
    (nonPenal : ¬ mustPledgePenalty claimant)
    : ∃ x y z, identifies x y z ∧ ¬ mustPledgePenalty x := ⟨claimant, union, obstacle, particulars, nonPenal⟩

/-- ST Suppl. 55.10. Availability of evidence and interested relatives (reply 2). -/
theorem absence_of_a_kindred_witness_and_a_silent_family_can_ground_suspicion_of_an_outsider_without_universally_excluding_outsiders
    (E : Type)
    (unsupported supported : E)
    (outsider canProveThroughFamily admissible : E → Prop)
    (one : outsider unsupported ∧ ¬ canProveThroughFamily unsupported ∧ ¬ admissible unsupported)
    (other : outsider supported ∧ canProveThroughFamily supported ∧ admissible supported)
    : (∃ x, outsider x ∧ ¬ admissible x) ∧ (∃ x, outsider x ∧ admissible x) := ⟨⟨unsupported, one.1, one.2.2⟩, ⟨supported, other.1, other.2.2⟩⟩

/-- ST Suppl. 55.10. Giving notice before the marriage (reply 3). -/
theorem an_obstacle_can_be_reported_before_marriage_even_when_no_existing_marriage_can_yet_be_accused
    (E : Type)
    (betrothed : E)
    (existingMarriage mayChallenge mayWarn : E → Prop)
    (onlyPromise : ¬ existingMarriage betrothed)
    (challengeRequiresObject : ∀ x, mayChallenge x → existingMarriage x)
    (report : mayWarn betrothed)
    : mayWarn betrothed ∧ ¬ mayChallenge betrothed := ⟨report, fun h => onlyPromise (challengeRequiresObject betrothed h)⟩

inductive ExplanationOfEarlierSilence where
  | absentFromDiocese | disablingIllness | tooYoung | otherLegitimateObstacle | noEarlierObstacle
def hearsLateChallenger : ExplanationOfEarlierSilence → Bool → Bool → Bool
  | .noEarlierObstacle, swornLaterDiscovery, swornNoMalice => swornLaterDiscovery && swornNoMalice
  | _, _, _ => true
theorem the_reported_decretal_allows_a_late_challenge_after_excused_silence_or_a_sworn_later_discovery :
    hearsLateChallenger .absentFromDiocese false false = true ∧
    hearsLateChallenger .disablingIllness false false = true ∧
    hearsLateChallenger .tooYoung false false = true ∧
    hearsLateChallenger .otherLegitimateObstacle false false = true ∧
    (∀ learned noMalice, hearsLateChallenger .noEarlierObstacle learned noMalice = true ↔
       learned = true ∧ noMalice = true) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro learned noMalice
  cases learned <;> cases noMalice <;> decide

/-- ST Suppl. 55.11. A general qualification and special evidentiary rules (objection 1). -/
theorem the_objectors_comparison_of_witness_lists_presupposes_unrestricted_admissibility_of_qualified_outsiders
    (E : Type)
    (outsider : E)
    (unexceptionable admitted : E → Prop)
    (generalQualification : unexceptionable outsider)
    (refused : ¬ admitted outsider)
    : ¬ (∀ x, unexceptionable x → admitted x) := fun h => refused (h outsider generalQualification)

/-- ST Suppl. 55.11. Private hatred or affection (objection 2). -/
theorem grounds_for_suspecting_partisanship_would_exclude_every_relative_only_if_every_relative_were_suspect_on_the_relevant_facts
    (E : Type)
    (relative : E)
    (biased acceptable : E → Prop)
    (accusationOfInterest : biased relative)
    (exclusion : ∀ x, biased x → ¬ acceptable x)
    : ¬ acceptable relative := exclusion relative accusationOfInterest

/-- ST Suppl. 55.11. One accuser also serving as witness (objection 3). -/
theorem the_duplicate_role_objection_transfers_the_prohibition_from_property_cases_to_marital_cases_only_under_a_monotonic_procedural_rule
    (E : Type)
    (property marriage : E)
    (favored : E → Nat)
    (combinedRoles : E → Prop)
    (ranking : favored property < favored marriage)
    (propertyRule : ¬ combinedRoles property)
    (transfer : ∀ x y, favored x < favored y → combinedRoles y → combinedRoles x)
    : ¬ combinedRoles marriage := fun h => propertyRule (transfer property marriage ranking h)

/-- ST Suppl. 55.11. Evidence before a judicial decision (contrary argument 1). -/
theorem a_judge_who_needs_warrant_for_a_doubtful_fact_has_a_reason_to_receive_the_testimony_that_supplies_it
    (E : Type)
    (caseAtIssue : E)
    (needsEvidence witnessesCanSupply mayReceiveWitnesses : E → Prop)
    (doubt : needsEvidence caseAtIssue)
    (testimony : witnessesCanSupply caseAtIssue)
    (rule : ∀ x, needsEvidence x → witnessesCanSupply x → mayReceiveWitnesses x)
    : mayReceiveWitnesses caseAtIssue := rule caseAtIssue doubt testimony

inductive SpecialMarriageProcedure where
  | combinedAccuserWitness | calumnyOathOmitted | relativeTestimony | contumacyBeforeJoinder
  | hearsayPermitted | witnessesAfterPublication
  deriving DecidableEq
def historicalProcedureList : List SpecialMarriageProcedure :=
  [.combinedAccuserWitness, .calumnyOathOmitted, .relativeTestimony, .contumacyBeforeJoinder,
   .hearsayPermitted, .witnessesAfterPublication]
theorem the_six_reported_procedural_exceptions_include_dual_roles_relative_witnesses_and_later_testimony :
    historicalProcedureList.length = 6 ∧
    (∀ feature : SpecialMarriageProcedure, feature ∈ historicalProcedureList) := by
  refine ⟨rfl, ?_⟩
  intro feature
  cases feature <;> decide

end Aquinas.Supplement
