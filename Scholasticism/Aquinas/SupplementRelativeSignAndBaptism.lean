import Scholasticism.Aquinas.SupplementMaritalSignAndOrders

namespace Aquinas.Supplement

/-- ST Suppl. 66.3. The alleged priority of the candidate’s own history (objection 1). -/
theorem a_rule_about_personal_defects_applies_to_a_partner_relative_qualification_only_if_the_two_bearers_are_interchangeable
    (E : Type)
    (self partner : E)
    (historyOfPerson followsUnderRule : E → Prop)
    (sameDescription : historyOfPerson self ∧ historyOfPerson partner)
    (personalCase : ¬ followsUnderRule self)
    (transfer : followsUnderRule partner → followsUnderRule self)
    : ¬ followsUnderRule partner ∧ historyOfPerson partner := ⟨fun h => personalCase (transfer h), sameDescription.2⟩

/-- ST Suppl. 66.3. A single partner across two occasions (objection 2). -/
theorem an_earlier_and_a_later_union_with_the_same_person_do_not_provide_two_distinct_partners
    (E : Type)
    (earlierPartner spouse : E)
    (identityOfPartner : earlierPartner = spouse)
    : ¬ (∃ p, p = earlierPartner ∧ p ≠ spouse) := fun ⟨_, he, hs⟩ => hs (he.trans identityOfPartner)

/-- ST Suppl. 66.3. An objection from ignorance (objection 3). -/
theorem ignorance_of_a_fact_excludes_the_historical_disqualification_only_if_the_disqualification_requires_voluntary_fault
    (E : Type)
    (candidate : E)
    (knowsCircumstance liableToHistoricalBar : E → Prop)
    (lackOfKnowledge : ¬ knowsCircumstance candidate)
    (allegedVoluntaryCondition : ∀ x, liableToHistoricalBar x → knowsCircumstance x)
    : ¬ liableToHistoricalBar candidate := fun h => lackOfKnowledge (allegedVoluntaryCondition candidate h)

/-- ST Suppl. 66.3. The timing of the partner’s later wrong (objection 4). -/
theorem a_later_offense_of_the_partner_cannot_by_itself_establish_a_formal_feature_of_the_candidates_earlier_marital_act
    (E : Type)
    (candidate partner : E)
    (commitsLaterOffense : E → Prop)
    (candidatePerformedFurtherAct : E → Prop)
    (partnersOffense : commitsLaterOffense partner)
    (noFurtherAct : ¬ candidatePerformedFurtherAct candidate)
    : ¬ (commitsLaterOffense partner → candidatePerformedFurtherAct candidate) := fun h => noFurtherAct (h partnersOffense)

/-- ST Suppl. 66.3. The decree attributed to Gregory (contrary argument 1). -/
theorem the_rule_attributed_to_gregory_makes_the_specified_case_a_disciplinary_bar_to_admission
    (E : Type)
    (candidate : E)
    (coveredByGregoriana authorizedAdmission : E → Prop)
    (historicalCase : coveredByGregoriana candidate)
    (direction : ∀ x, coveredByGregoriana x → ¬ authorizedAdmission x)
    : ¬ authorizedAdmission candidate := direction candidate historicalCase

def partnerRelativeSignCondition (_ownHistory meetsConditionInPartner : Bool) : Bool :=
  meetsConditionInPartner
theorem a_marital_action_specified_by_its_other_term_can_vary_with_that_partner_while_the_candidates_own_history_is_fixed
    (ownHistory partnerHistory : Bool) :
    (partnerRelativeSignCondition false partnerHistory = partnerRelativeSignCondition true partnerHistory) ∧
      partnerRelativeSignCondition ownHistory false ≠ partnerRelativeSignCondition ownHistory true := by
  simp [partnerRelativeSignCondition]

/-- ST Suppl. 66.3. The opinion preferred in the same-partner case (reply 2). -/
theorem under_the_authors_preferred_single_partner_test_identity_of_the_earlier_partner_defeats_the_alleged_plurality
    (E : Type)
    (former spouse : E)
    (divisionInPartners : Prop)
    (identical : former = spouse)
    (divisionRequiresDistinct : divisionInPartners → former ≠ spouse)
    : ¬ divisionInPartners := fun h => divisionRequiresDistinct h identical

/-- ST Suppl. 66.3. The external feature and an inculpable mistake (reply 3). -/
theorem a_qualification_based_on_an_external_feature_of_the_sign_does_not_require_knowledge_of_that_feature_when_the_law_requires_no_guilty_intention
    (E : Type)
    (candidate : E)
    (signAsDescribed knowsFeature administrativeBar : E → Prop)
    (feature : signAsDescribed candidate)
    (unknowing : ¬ knowsFeature candidate)
    (disciplinaryRule : ∀ x, signAsDescribed x → administrativeBar x)
    : administrativeBar candidate ∧ ¬ knowsFeature candidate := ⟨disciplinaryRule candidate feature, unknowing⟩

/-- ST Suppl. 66.3. A subsequent marital act and the disputed rule (reply 4). -/
theorem a_partner_s_later_act_and_the_candidates_subsequent_marital_act_are_distinct_conditions_under_the_preferred_historical_rule
    (E : Type)
    (earlier later : E)
    (candidateActsAfterwards historicalResult : E → Prop)
    (noLaterActYet : ¬ candidateActsAfterwards earlier)
    (afterResumption : candidateActsAfterwards later)
    (criterion : ∀ x, historicalResult x ↔ candidateActsAfterwards x)
    : ¬ historicalResult earlier ∧ historicalResult later := ⟨fun h => noLaterActYet ((criterion earlier).mp h), (criterion later).mpr afterResumption⟩

/-- ST Suppl. 66.4. The text attributed to Jerome on Titus (objection 1). -/
theorem jeromes_reported_view_would_clear_the_candidate_only_if_the_relevant_bar_is_interpreted_as_removed_by_baptism
    (E : Type)
    (candidate : E)
    (baptizedAfterEarlierUnion freeOfRelevantBar : E → Prop)
    (candidateHistory : baptizedAfterEarlierUnion candidate)
    (readingOfJerome : ∀ x, baptizedAfterEarlierUnion x → freeOfRelevantBar x)
    : freeOfRelevantBar candidate := readingOfJerome candidate candidateHistory

/-- ST Suppl. 66.4. The argument from the greater to the lesser (objection 2). -/
theorem an_effect_graver_than_a_second_effect_does_not_itself_give_an_agent_power_to_remove_both
    (E : Type)
    (guilt irregularity : E)
    (gravity : E → Nat)
    (baptismRemoves : E → Prop)
    (rank : gravity irregularity < gravity guilt)
    (greaterRemoved : baptismRemoves guilt)
    (lesserRemains : ¬ baptismRemoves irregularity)
    : ¬ (∀ x y, gravity x < gravity y → baptismRemoves y → baptismRemoves x) := fun h => lesserRemains (h irregularity guilt rank greaterRemoved)

/-- ST Suppl. 66.4. Which penalties are removed (objection 3). -/
theorem calling_a_status_a_penalty_is_insufficient_to_put_it_under_a_rule_for_penalties_imposed_for_sin
    (E : Type)
    (status : E)
    (followsHistoricalAct removedAtBaptism : E → Prop)
    (connection : followsHistoricalAct status)
    (broadRule : ∀ x, followsHistoricalAct x → removedAtBaptism x)
    : removedAtBaptism status := broadRule status connection

/-- ST Suppl. 66.4. The objection from conformity to Christ (objection 4). -/
theorem spiritual_conformity_would_erase_a_feature_of_bodily_history_only_if_the_two_respects_were_assimilated
    (E : Type)
    (candidate : E)
    (conformsInMind undisruptedHistory : E → Prop)
    (baptismalEffect : conformsInMind candidate)
    (assumedTransfer : ∀ x, conformsInMind x → undisruptedHistory x)
    : undisruptedHistory candidate := assumedTransfer candidate baptismalEffect

/-- ST Suppl. 66.4. The analogy with the rites of the older law (objection 5). -/
theorem greater_dignity_of_a_later_rite_does_not_imply_an_earlier_rites_specialized_effect_without_a_transfer_rule
    (E : Type)
    (earlier later : E)
    (rankOf : E → Nat)
    (removesThisDisability : E → Prop)
    (rank : rankOf earlier < rankOf later)
    (ancientRite : removesThisDisability earlier)
    (allegedTransfer : ∀ x y, rankOf x < rankOf y → removesThisDisability x → removesThisDisability y)
    : removesThisDisability later := allegedTransfer earlier later rank ancientRite

/-- ST Suppl. 66.4. Augustine on a marriage before baptism (contrary argument 1). -/
theorem augustines_argument_depends_on_an_unchanged_marital_history_serving_as_a_sign_apart_from_guilt
    (E : Type)
    (candidate : E)
    (priorUnionRemains priorGuiltRemains : E → Prop)
    (distinction : priorUnionRemains candidate ∧ ¬ priorGuiltRemains candidate)
    : ¬ (∀ x, priorUnionRemains x → priorGuiltRemains x) := fun h => distinction.2 (h candidate distinction.1)

/-- ST Suppl. 66.4. Augustine’s comparison with the veil (contrary argument 2). -/
theorem the_analogy_from_the_ancient_rite_for_virgins_uses_a_bodily_history_that_baptism_does_not_rewrite
    (E : Type)
    (person : E)
    (baptized previousBodilyHistory : E → Prop)
    (historicalExample : baptized person ∧ previousBodilyHistory person)
    : ¬ (∀ x, baptized x → ¬ previousBodilyHistory x) := fun h => h person historicalExample.1 historicalExample.2

/-- ST Suppl. 66.4. Two readings of Jerome (reply 1). -/
theorem increased_ease_of_dispensation_and_absence_of_any_bar_are_independent_claims
    (E : Type)
    (candidate : E)
    (easierDispensation barStillApplies : E → Prop)
    (narrowInterpretation : easierDispensation candidate ∧ barStillApplies candidate)
    : ¬ (∀ x, easierDispensation x → ¬ barStillApplies x) := fun h => h candidate narrowInterpretation.1 narrowInterpretation.2

/-- ST Suppl. 66.4. What the sacrament is ordered to effect (reply 2). -/
theorem absence_of_ordained_power_over_a_particular_effect_blocks_the_inference_from_the_size_of_another_effect
    (E : Type)
    (irregularity : E)
    (orderedTo removes : E → Prop)
    (noSuchEnd : ¬ orderedTo irregularity)
    (efficacyWithinEnd : ∀ x, removes x → orderedTo x)
    : ¬ removes irregularity := fun h => noSuchEnd (efficacyWithinEnd irregularity h)

/-- ST Suppl. 66.4. A penalty already imposed and a prior state (reply 3). -/
theorem remission_of_an_imposed_penalty_does_not_logically_restore_a_prior_bodily_state
    (E : Type)
    (baptizedPerson : E)
    (imposedPenaltyRemoved earlierStateRestored : E → Prop)
    (counterexample : imposedPenaltyRemoved baptizedPerson ∧ ¬ earlierStateRestored baptizedPerson)
    : ¬ (∀ x, imposedPenaltyRemoved x → earlierStateRestored x) := fun h => counterexample.2 (h baptizedPerson counterexample.1)

/-- ST Suppl. 66.4. Mind and bodily history (reply 4). -/
theorem conformity_in_virtue_does_not_imply_a_retroactive_change_in_a_marital_history
    (E : Type)
    (candidate : E)
    (conformsInVirtue priorHistoryChanged : E → Prop)
    (twoRespects : conformsInVirtue candidate ∧ ¬ priorHistoryChanged candidate)
    : ¬ (∀ x, conformsInVirtue x → priorHistoryChanged x) := fun h => twoRespects.2 (h candidate twoRespects.1)

/-- ST Suppl. 66.4. Different remedial rites (reply 5). -/
theorem two_rites_can_differ_in_their_assigned_effects_when_the_first_targets_a_transient_disability_and_the_second_has_a_different_end
    (E : Type)
    (oldRite baptism : E)
    (targetsTransientDisability : E → Prop)
    (ancientPurpose : targetsTransientDisability oldRite)
    (baptismalPurpose : ¬ targetsTransientDisability baptism)
    : oldRite ≠ baptism := fun h => baptismalPurpose (h ▸ ancientPurpose)

end Aquinas.Supplement
