import Scholasticism.Aquinas.SupplementPermissionAndGrounds

namespace Aquinas.Supplement

/-- ST Suppl. 67.5. Repair after a wrong (objection 1). -/
theorem the_claim_that_every_wrong_can_be_undone_by_its_author_conflicts_with_an_irrevocable_writ
    (E : Type)
    (writ : E)
    (wrong retractable : E → Prop)
    (firstReading : wrong writ)
    (closed : ¬ retractable writ)
    : ¬ (∀ e, wrong e → retractable e) := fun h => closed (h writ firstReading)

/-- ST Suppl. 67.5. The continuing moral precept (objection 2). -/
theorem a_lasting_duty_to_forgive_does_not_of_itself_confer_power_to_revoke_a_statutory_consequence
    (E : Type)
    (caseOfDismissal : E)
    (forgive revokeConsequence : E → Prop)
    (differentPowers : forgive caseOfDismissal ∧ ¬ revokeConsequence caseOfDismissal)
    : ¬ (∀ c, forgive c → revokeConsequence c) := fun h => differentPowers.2 (h caseOfDismissal differentPowers.1)

/-- ST Suppl. 67.5. The stated reason in Deuteronomy (objection 3). -/
theorem a_prohibition_triggered_only_by_a_further_union_is_inapplicable_between_dismissal_and_that_union
    (E : Type)
    (intermediate : E)
    (barred newUnion : E → Prop)
    (narrowReading : ∀ x, barred x → newUnion x)
    (beforeUnion : ¬ newUnion intermediate)
    : ¬ barred intermediate := fun h => beforeUnion (narrowReading intermediate h)

/-- ST Suppl. 67.5. The former husband in Deuteronomy 24 (contrary argument 1). -/
theorem a_stated_prohibition_on_return_blocks_the_proposed_reconciliation_in_its_statutory_case
    (E : Type)
    (priorHusband : E)
    (underReturnBar mayTakeBack : E → Prop)
    (prohibition : ∀ p, underReturnBar p → ¬ mayTakeBack p)
    (textApplies : underReturnBar priorHusband)
    : ¬ mayTakeBack priorHusband := prohibition priorHusband textApplies

inductive IntervalAfterWrit where | beforeAnotherUnion | afterAnotherUnion
inductive RationaleForReturnBar where | consequenceOfAnotherUnion | deterrenceAtDismissal
def priorHusbandBarred : RationaleForReturnBar → IntervalAfterWrit → Bool
  | .consequenceOfAnotherUnion, .beforeAnotherUnion => false
  | _, _ => true
theorem the_two_readings_bar_return_after_a_later_union_and_diverge_in_the_interval_after_dismissal :
    (∀ reason, priorHusbandBarred reason .afterAnotherUnion = true) ∧
    priorHusbandBarred .consequenceOfAnotherUnion .beforeAnotherUnion ≠
      priorHusbandBarred .deterrenceAtDismissal .beforeAnotherUnion := by
  constructor
  · intro reason
    cases reason <;> rfl
  · decide

/-- ST Suppl. 67.5. Deterrence at the time of decision (reply 1). -/
theorem a_rule_intended_to_deter_dismissal_can_make_its_consequence_irrevocable_even_for_a_regretful_husband
    (E : Type)
    (husband : E)
    (dismissed regrets canReverse : E → Prop)
    (choice : dismissed husband ∧ regrets husband)
    (deterrentRule : ∀ h, dismissed h → ¬ canReverse h)
    : regrets husband ∧ ¬ canReverse husband := ⟨choice.2, deterrentRule husband choice.1⟩

/-- ST Suppl. 67.5. The object of forgiveness (reply 2). -/
theorem releasing_a_grudge_and_removing_a_divinely_fixed_penalty_are_distinct_acts_in_the_sources_analysis
    (E : Type)
    (grudge penalty : E)
    (canRelease : E → Prop)
    (personal : canRelease grudge)
    (fixed : ¬ canRelease penalty)
    : grudge ≠ penalty := fun h => fixed (h ▸ personal)

/-- ST Suppl. 67.6. Malachi and hostility (objection 1). -/
theorem the_malachi_reading_locates_hostility_immediately_before_dismissal_in_the_granted_argument
    (E : Type)
    (verse dismissal : E)
    (mentionsHatred licensesOnHostility : E → Prop)
    (citedFor : E → E → Prop)
    (passage : mentionsHatred verse ∧ citedFor verse dismissal)
    (construal : ∀ v d, mentionsHatred v → citedFor v d → licensesOnHostility d)
    : licensesOnHostility dismissal := construal verse dismissal passage.1 passage.2

/-- ST Suppl. 67.6. Deuteronomy and loss of favor (objection 2). -/
theorem the_deuteronomic_construction_distinguishes_a_cited_ground_from_the_loss_of_favor_it_occasions
    (E : Type)
    (ground : E)
    (groundForLoss supportsHostilityReading : E → Prop)
    (citation : groundForLoss ground)
    (construction : ∀ g, groundForLoss g → supportsHostilityReading g)
    : supportsHostilityReading ground := construction ground citation

/-- ST Suppl. 67.6. Two criteria of priority (contrary argument 1). -/
theorem priority_by_opposition_to_a_marital_good_does_not_determine_proximity_in_a_causal_sequence
    (E : Type)
    (defect hatred : E)
    (directlyOpposesEnd immediateMotive : E → Prop)
    (remoteCause : directlyOpposesEnd defect ∧ ¬ immediateMotive defect)
    (proximateCause : immediateMotive hatred)
    : (¬ (∀ x, directlyOpposesEnd x → immediateMotive x)) ∧ defect ≠ hatred := ⟨fun h => remoteCause.2 (h defect remoteCause.1), fun e => remoteCause.2 (e ▸ proximateCause)⟩

/-- ST Suppl. 67.6. A counterexample involving virtue (contrary argument 2). -/
theorem taking_hostility_alone_as_a_sufficient_ground_would_include_the_objectors_case_of_hostility_toward_virtue
    (E : Type)
    (virtueCase : E)
    (hated justifiedGround : E → Prop)
    (objection : hated virtueCase ∧ ¬ justifiedGround virtueCase)
    : ¬ (∀ x, hated x → justifiedGround x) := fun h => objection.2 (h virtueCase objection.1)

/-- ST Suppl. 67.6. Deuteronomy 22 and an unfounded accusation (contrary argument 3). -/
theorem the_personal_bar_for_a_false_accusation_supplies_a_counterexample_to_unrestricted_sufficiency_of_hostility
    (E : Type)
    (accuser : E)
    (hostile mayDismiss : E → Prop)
    (caseInLaw : hostile accuser ∧ ¬ mayDismiss accuser)
    : ¬ (∀ x, hostile x → mayDismiss x) := fun h => caseInLaw.2 (h accuser caseInLaw.1)

/-- ST Suppl. 67.6. The range of remote grounds (co.). -/
theorem the_narrower_account_of_remote_grounds_requires_both_later_onset_and_an_impediment_to_offspring
    (E : Type)
    (groundCase : E)
    (bodilyOrBehavioral aroseAfter impedesOffspring : E → Prop)
    (counterexample : bodilyOrBehavioral groundCase ∧ ¬ aroseAfter groundCase)
    : (∀ x, (bodilyOrBehavioral x ∧ aroseAfter x ∧ impedesOffspring x) → bodilyOrBehavioral x) ∧ ¬ (∀ x, bodilyOrBehavioral x → (aroseAfter x ∧ impedesOffspring x)) := ⟨fun _ h => h.1, fun h => counterexample.2 (h groundCase counterexample.1).1⟩

/-- ST Suppl. 67.6. The third printed answer (reply 1). -/
theorem a_condition_that_generates_hostility_precedes_the_immediate_motive_in_the_sources_sequence
    (E : Type)
    (condition host dismissal : E)
    (causes : E → E → Prop)
    (first : causes condition host)
    (second : causes host dismissal)
    : ∃ intermediate, causes condition intermediate ∧ causes intermediate dismissal := ⟨host, first, second⟩

/-- ST Suppl. 67.6. The fourth printed answer (reply 2). -/
theorem being_hated_on_an_occasion_does_not_establish_that_a_good_quality_is_an_intrinsic_ground_of_hatred
    (E : Type)
    (virtue : E)
    (occasion intrinsicallyHateful : E → Prop)
    (distinction : occasion virtue ∧ ¬ intrinsicallyHateful virtue)
    : ¬ (∀ x, occasion x → intrinsicallyHateful x) := fun h => distinction.2 (h virtue distinction.1)

/-- ST Suppl. 67.6. The fifth printed answer (reply 3). -/
theorem a_penalty_attached_to_a_particular_husband_removes_his_power_under_an_otherwise_applicable_permission
    (E : Type)
    (accusedFalsely otherPenalCase : E)
    (subjectToPersonalBar permitted : E → Prop)
    (twoCases : subjectToPersonalBar accusedFalsely ∧ subjectToPersonalBar otherPenalCase)
    (penalty : ∀ h, subjectToPersonalBar h → ¬ permitted h)
    : ¬ permitted accusedFalsely ∧ ¬ permitted otherPenalCase := ⟨penalty accusedFalsely twoCases.1, penalty otherPenalCase twoCases.2⟩

/-- ST Suppl. 67.7. Justice and the written record (objection 1). -/
theorem a_requirement_to_show_sufficient_grounds_does_not_by_itself_specify_the_level_of_detail_in_the_writ
    (E : Type)
    (writ : E)
    (attestsSufficiency namesParticulars : E → Prop)
    (generalForm : attestsSufficiency writ ∧ ¬ namesParticulars writ)
    : ¬ (∀ x, attestsSufficiency x → namesParticulars x) := fun h => generalForm.2 (h writ generalForm.1)

/-- ST Suppl. 67.7. One purpose among several (objection 2). -/
theorem a_writ_with_a_later_legal_use_can_be_purposeful_without_listing_the_specific_reasons
    (E : Type)
    (writ : E)
    (recordsReasons servesLaterUnion : E → Prop)
    (otherUse : servesLaterUnion writ ∧ ¬ recordsReasons writ)
    : ¬ (∀ x, servesLaterUnion x → recordsReasons x) := fun h => otherUse.2 (h writ otherUse.1)

/-- ST Suppl. 67.7. Lombard’s wording (objection 3). -/
theorem an_assertion_that_reasons_were_written_underdetermines_whether_the_document_specified_each_reason
    (E : Type)
    (general particular : E)
    (recordsReasons namesIndividualGrounds : E → Prop)
    (both : recordsReasons general ∧ recordsReasons particular)
    (differ : ¬ namesIndividualGrounds general ∧ namesIndividualGrounds particular)
    : ¬ (∀ form, recordsReasons form → namesIndividualGrounds form) ∧ general ≠ particular := ⟨fun h => differ.1 (h general both.1), fun e => differ.1 (e ▸ differ.2)⟩

/-- ST Suppl. 67.7. The dilemma concerning public particulars (contrary argument 1). -/
theorem the_contrary_argument_distinguishes_two_adverse_consequences_of_specifying_the_grounds
    (E : Type)
    (writ : E)
    (sufficient blocksRemarriage disclosesInjustice : E → Prop)
    (first : sufficient writ → blocksRemarriage writ)
    (second : ¬ sufficient writ → disclosesInjustice writ)
    : blocksRemarriage writ ∨ disclosesInjustice writ := by
  by_cases h : sufficient writ
  · exact Or.inl (first h)
  · exact Or.inr (second h)

/-- ST Suppl. 67.7. General certification and the delay of writing (co.). -/
theorem a_general_attestation_can_serve_as_a_credential_and_the_writing_interval_can_permit_counsel_without_disclosure_of_particulars
    (E : Type)
    (writ : E)
    (generalAttestation itemizedGrounds usableAtRemarriage draftingAllowsCounsel : E → Prop)
    (form : generalAttestation writ ∧ ¬ itemizedGrounds writ)
    (josephus : generalAttestation writ → usableAtRemarriage writ)
    (augustine : draftingAllowsCounsel writ)
    : ∃ w, usableAtRemarriage w ∧ draftingAllowsCounsel w ∧ ¬ itemizedGrounds w := ⟨writ, josephus form.1, augustine, form.2⟩

end Aquinas.Supplement
