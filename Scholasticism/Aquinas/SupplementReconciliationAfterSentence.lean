import Scholasticism.Aquinas.SupplementProcedureAndParity

namespace Aquinas.Supplement

/-- ST Suppl. 62.5. A consequence of permanent separation (objection 1). -/
theorem the_argument_from_an_involuntary_obligation_to_continence_requires_treating_an_incidental_obligation_as_unconditional
    (E : Type)
    (spouse : E)
    (noNewUnion separated boundToContinence : E → Prop)
    (permanentSeparation : separated spouse)
    (consequence : ∀ x, separated x → noNewUnion x → boundToContinence x)
    (allegedImmunity : ¬ boundToContinence spouse)
    : ¬ noNewUnion spouse := fun h => allegedImmunity (consequence spouse permanentSeparation h)

/-- ST Suppl. 62.5. The prediction of further wrongdoing (objection 2). -/
theorem a_claim_about_the_risk_of_further_wrong_could_authorize_remarriage_only_if_it_overrode_the_claim_of_the_existing_bond
    (E : Type)
    (person : E)
    (facesRisk mayRemarry : E → Prop)
    (allegedRisk : facesRisk person)
    (assertedPrinciple : ∀ x, facesRisk x → mayRemarry x)
    : mayRemarry person := assertedPrinciple person allegedRisk

/-- ST Suppl. 62.5. The objection’s enumeration of obligations (objection 3). -/
theorem release_from_both_shared_life_and_performance_does_not_establish_the_end_of_every_marital_obligation
    (E : Type)
    (marriage : E)
    (mustCohabit mustPerform bondPersists : E → Prop)
    (separated : ¬ mustCohabit marriage ∧ ¬ mustPerform marriage)
    (priorBond : bondPersists marriage)
    : ¬ (∀ x, ¬ mustCohabit x → ¬ mustPerform x → ¬ bondPersists x) := fun h => h marriage separated.1 separated.2 priorBond

/-- ST Suppl. 62.5. The scope of the exception in Matthew 19 (objection 4). -/
theorem excepting_the_dismissal_does_not_exceptionally_authorize_the_new_union
    (E : Type)
    (dismissal newContract : E)
    (coveredByException : E → Prop)
    (restrictedScope : coveredByException dismissal ∧ ¬ coveredByException newContract)
    : dismissal ≠ newContract := fun h => restrictedScope.2 (h ▸ restrictedScope.1)

/-- ST Suppl. 62.5. The Pauline instruction after separation (contrary argument 1). -/
theorem pauls_instruction_to_remain_unmarried_applies_to_the_departed_spouse_in_the_case_he_specifies
    (E : Type)
    (spouse : E)
    (departed isToRemainUnmarried : E → Prop)
    (caseAtIssue : departed spouse)
    (apostolicPrecept : ∀ x, departed x → isToRemainUnmarried x)
    : isToRemainUnmarried spouse := apostolicPrecept spouse caseAtIssue

/-- ST Suppl. 62.5. The incentive alleged by the contrary (contrary argument 2). -/
theorem if_an_offense_secured_eligibility_for_a_desired_subsequent_marriage_it_would_confer_a_benefit_through_that_offense
    (E : Type)
    (offense : E)
    (securesDesiredUnion benefitsFromFault : E → Prop)
    (wouldBenefit : ∀ x, securesDesiredUnion x → benefitsFromFault x)
    (exclusion : ¬ benefitsFromFault offense)
    : ¬ securesDesiredUnion offense := fun h => exclusion (wouldBenefit offense h)

/-- ST Suppl. 62.5. An obligation arising from circumstances (reply 1). -/
theorem a_special_condition_can_entail_continence_even_if_continence_is_not_required_of_everyone_by_itself
    (E : Type)
    (spouse : E)
    (cannotResumeUnion forbiddenNewUnion continentByCircumstance : E → Prop)
    (barOnResumption : cannotResumeUnion spouse)
    (bond : forbiddenNewUnion spouse)
    (consequence : ∀ x, cannotResumeUnion x → forbiddenNewUnion x → continentByCircumstance x)
    : continentByCircumstance spouse := consequence spouse barOnResumption bond

/-- ST Suppl. 62.5. Two possible outcomes of the penalty (reply 2). -/
theorem failure_of_the_predicted_deterrent_does_not_transfer_responsibility_for_one_spouses_offense_to_both
    (E : Type)
    (guilty other : E)
    (sharesFault : E → Prop)
    (afterFailedDeterrence : sharesFault guilty)
    (avoidsComplicity : ¬ sharesFault other)
    : (∃ x, sharesFault x) ∧ ¬ (∀ x, sharesFault x) := ⟨⟨guilty, afterFailedDeterrence⟩, fun h => avoidsComplicity (h other)⟩

/-- ST Suppl. 62.5. An erroneous judgment and an intervening vow (reply 3). -/
theorem a_reversal_for_false_testimony_distinguishes_an_obligation_to_perform_from_a_right_to_demand_performance
    (E : Type)
    (spouse : E)
    (returned mustPerform mayDemand : E → Prop)
    (reinstatement : returned spouse)
    (distinction : ∀ p, returned p → mustPerform p ∧ ¬ mayDemand p)
    : mustPerform spouse ∧ ¬ mayDemand spouse := distinction spouse reinstatement

/-- ST Suppl. 62.5. The grammatical reach of the Gospel exception (reply 4). -/
theorem the_dismissal_allowed_by_the_gospel_clause_can_coexist_with_a_bar_to_a_new_contract
    (E : Type)
    (spouse : E)
    (dismissalPermitted remarriagePermitted : E → Prop)
    (clause : dismissalPermitted spouse)
    (earlierBond : ¬ remarriagePermitted spouse)
    : ¬ (∀ x, dismissalPermitted x → remarriagePermitted x) := fun h => earlierBond (h spouse clause)

/-- ST Suppl. 62.6. Finality of the sentence (objection 1). -/
theorem finality_of_the_initial_sentence_bars_reconciliation_only_if_that_sentence_commanded_continuing_separation
    (E : Type)
    (earlierSentence : E)
    (commandsSeparation incompatibleWithReturn : E → Prop)
    (objectorsReading : commandsSeparation earlierSentence)
    (consequence : ∀ x, commandsSeparation x → incompatibleWithReturn x)
    : incompatibleWithReturn earlierSentence := consequence earlierSentence objectorsReading

/-- ST Suppl. 62.6. The distinction between permission and enforceability (objection 2). -/
theorem inability_to_compel_reconciliation_proves_impossibility_only_if_every_permitted_reconciliation_would_be_compulsory
    (E : Type)
    (spouse : E)
    (mayReconcile canCompel : E → Prop)
    (noCompulsion : ¬ canCompel spouse)
    (proposedImplication : ∀ x, mayReconcile x → canCompel x)
    : ¬ mayReconcile spouse := fun h => noCompulsion (proposedImplication spouse h)

/-- ST Suppl. 62.6. A spouse recalled after separation (objection 3). -/
theorem the_former_sentence_removes_a_duty_to_return_only_if_it_permanently_extinguished_the_injured_spouses_right_of_recall
    (E : Type)
    (spouse : E)
    (formerSentence rightOfRecall mustReturnIfRecalled : E → Prop)
    (sentence : formerSentence spouse)
    (allegedEffect : ∀ x, formerSentence x → ¬ rightOfRecall x)
    (dependence : ∀ x, mustReturnIfRecalled x → rightOfRecall x)
    : ¬ mustReturnIfRecalled spouse := fun h => allegedEffect spouse sentence (dependence spouse h)

/-- ST Suppl. 62.6. Misconduct by the previously innocent claimant (objection 4). -/
theorem lack_of_a_private_right_to_demand_reconciliation_would_exclude_all_remedies_only_if_no_public_officer_could_act_independently
    (E : Type)
    (caseAtIssue : E)
    (privateRemedy anyRemedy : E → Prop)
    (privateUnavailable : ¬ privateRemedy caseAtIssue)
    (assumedExhaustion : ∀ x, anyRemedy x → privateRemedy x)
    : ¬ anyRemedy caseAtIssue := fun h => privateUnavailable (assumedExhaustion caseAtIssue h)

/-- ST Suppl. 62.6. When the claimant’s own offense was hidden (objection 5). -/
theorem inability_to_prove_a_preexisting_defense_entails_absence_of_the_right_only_if_proof_is_constitutive_of_that_right
    (E : Type)
    (defense : E)
    (provable defenseExists : E → Prop)
    (missingProof : ¬ provable defense)
    (allegedNecessity : ∀ x, defenseExists x → provable x)
    : ¬ defenseExists defense := fun h => missingProof (allegedNecessity defense h)

/-- ST Suppl. 62.6. Paul’s alternative to remaining unmarried (contrary argument 1). -/
theorem the_two_options_in_pauls_instruction_include_reconciliation_as_an_available_course
    (E : Type)
    (spouse : E)
    (separated mayReconcile mayRemainUnmarried : E → Prop)
    (separation : separated spouse)
    (options : ∀ x, separated x → mayRemainUnmarried x ∧ mayReconcile x)
    : mayReconcile spouse := (options spouse separation).2

/-- ST Suppl. 62.6. The same reason after the sentence (contrary argument 2). -/
theorem the_same_reason_for_permitting_nonseparation_can_support_reconciliation_if_it_remains_present
    (E : Type)
    (before after : E)
    (sufficientReason mayLiveTogether : E → Prop)
    (beforeCase : sufficientReason before)
    (persistence : sufficientReason before → sufficientReason after)
    (commonPrinciple : ∀ x, sufficientReason x → mayLiveTogether x)
    : mayLiveTogether after := commonPrinciple after (persistence beforeCase)

/-- ST Suppl. 62.6. The legal force of the earlier decision (reply 1). -/
theorem a_license_to_separate_can_remain_true_even_when_the_spouses_choose_reconciliation
    (E : Type)
    (caseAtIssue : E)
    (licensedToSeparate reconciled : E → Prop)
    (earlierLicense : licensedToSeparate caseAtIssue)
    (laterChoice : reconciled caseAtIssue)
    : ¬ (∀ x, licensedToSeparate x → ¬ reconciled x) := fun h => h caseAtIssue earlierLicense laterChoice

/-- ST Suppl. 62.6. Repentance in conscience and in court (reply 2). -/
theorem cessation_of_guilt_before_god_does_not_itself_prove_remission_of_the_external_penalty_under_human_judgment
    (E : Type)
    (penitent : E)
    (remainsLiableBeforeGod remainsLiableInCourt : E → Prop)
    (forgiven : ¬ remainsLiableBeforeGod penitent)
    (externalConsequence : remainsLiableInCourt penitent)
    : ¬ (∀ x, ¬ remainsLiableBeforeGod x → ¬ remainsLiableInCourt x) := fun h => h penitent forgiven externalConsequence

/-- ST Suppl. 62.6. The exception of an authorized vow (reply 3). -/
theorem the_preserved_right_of_recall_imposes_return_in_the_historical_case_subject_to_the_exception_of_an_authorized_vow
    (E : Type)
    (spouse : E)
    (recalled authorizedVow owesReturn : E → Prop)
    (recall : recalled spouse)
    (noVow : ¬ authorizedVow spouse)
    (effectOfRecall : ∀ x, recalled x → ¬ authorizedVow x → owesReturn x)
    : owesReturn spouse := effectOfRecall spouse recall noVow

/-- ST Suppl. 62.6. Strict law and equity after the claimant’s later offense (reply 4). -/
theorem the_judges_equitable_power_to_act_on_the_judges_own_office_is_distinct_from_the_other_spouses_private_remedy
    (E : Type)
    (subsequentAdultery : E)
    (privateClaim judicialIntervention equitableConcern : E → Prop)
    (strictLaw : ¬ privateClaim subsequentAdultery)
    (concern : equitableConcern subsequentAdultery)
    (equity : ∀ x, equitableConcern x → judicialIntervention x)
    : judicialIntervention subsequentAdultery ∧ ¬ privateClaim subsequentAdultery := ⟨equity subsequentAdultery concern, strictLaw⟩

/-- ST Suppl. 62.6. The claimant’s prior concealed fault (reply 5). -/
theorem a_hidden_prior_offense_can_preserve_a_defense_and_leave_the_claimant_owing_both_forms_of_redress_when_asked
    (E : Type)
    (claimant : E)
    (defenseExists canProve owesPerformance owesReconciliation : E → Prop)
    (rightSurvives : defenseExists claimant)
    (concealed : ¬ canProve claimant)
    (requestFollowingDecree : ∀ x, defenseExists x → owesPerformance x ∧ owesReconciliation x)
    : (defenseExists claimant ∧ ¬ canProve claimant) ∧ owesPerformance claimant ∧ owesReconciliation claimant := ⟨⟨rightSurvives, concealed⟩, requestFollowingDecree claimant rightSurvives⟩

end Aquinas.Supplement
