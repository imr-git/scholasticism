import Scholasticism.Aquinas.SupplementGravityAndNaming

namespace Aquinas.Supplement

/-- ST Suppl. 66.1. Counting successive marriages (objection 1). -/
theorem two_spouses_living_at_different_times_can_be_distinct_members_of_a_history_without_being_contemporaries
    (E : Type)
    (first second : E)
    (earlier later : E → Prop)
    (firstTime : earlier first ∧ ¬ later first)
    (secondTime : later second ∧ ¬ earlier second)
    : first ≠ second ∧ (∃ x, earlier x) ∧ (∃ x, later x) := ⟨fun h => secondTime.2 (h ▸ firstTime.1), ⟨first, firstTime.1⟩, ⟨second, secondTime.1⟩⟩

/-- ST Suppl. 66.1. A comparison of apparent incontinence (objection 2). -/
theorem greater_intensity_of_desire_would_produce_the_same_irregularity_only_if_intensity_were_its_controlling_criterion
    (E : Type)
    (successiveMarriages otherRelations : E)
    (intensity : E → Nat)
    (irregular : E → Prop)
    (ranking : intensity successiveMarriages < intensity otherRelations)
    (otherCase : ¬ irregular otherRelations)
    (supposedCriterion : ∀ x y, intensity x < intensity y → irregular x → irregular y)
    : ¬ irregular successiveMarriages := fun h => otherCase (supposedCriterion successiveMarriages otherRelations ranking h)

/-- ST Suppl. 66.1. The objection’s incomplete disjunction (objection 3). -/
theorem counterexamples_to_contract_alone_and_bodily_union_alone_leave_open_a_criterion_requiring_both
    (E : Type)
    (contractOnly bodilyOnly : E)
    (expressedConsent physicalUnion : E → Prop)
    (firstCase : expressedConsent contractOnly ∧ ¬ physicalUnion contractOnly)
    (secondCase : physicalUnion bodilyOnly ∧ ¬ expressedConsent bodilyOnly)
    : ¬ (expressedConsent contractOnly ∧ physicalUnion contractOnly) ∧ ¬ (expressedConsent bodilyOnly ∧ physicalUnion bodilyOnly) := ⟨fun h => firstCase.2 h.2, fun h => secondCase.2 h.1⟩

/-- ST Suppl. 66.1. Essence and comparative perfection (reply 1). -/
theorem preservation_of_the_sacramental_essence_is_compatible_with_a_defect_of_comparative_signification_across_successive_unions
    (E : Type)
    (subsequent : E)
    (sacramentInItself fullySingleAcrossHistory : E → Prop)
    (successiveCase : sacramentInItself subsequent ∧ ¬ fullySingleAcrossHistory subsequent)
    : ¬ (∀ x, sacramentInItself x → fullySingleAcrossHistory x) := fun h => successiveCase.2 (h subsequent successiveCase.1)

/-- ST Suppl. 66.1. Intensity, persistence and signification (reply 2). -/
theorem greater_reported_intensity_of_desire_does_not_imply_the_same_permanent_attachment_or_a_defect_of_sacramental_signification
    (E : Type)
    (caseAtIssue : E)
    (stronglySuggestsDesire persistentAttachment signDefect : E → Prop)
    (caseFeatures : stronglySuggestsDesire caseAtIssue ∧ ¬ persistentAttachment caseAtIssue ∧ ¬ signDefect caseAtIssue)
    : ¬ (∀ x, stronglySuggestsDesire x → persistentAttachment x) ∧ ¬ (∀ x, stronglySuggestsDesire x → signDefect x) := ⟨fun h => caseFeatures.2.1 (h caseAtIssue caseFeatures.1), fun h => caseFeatures.2.2 (h caseAtIssue caseFeatures.1)⟩

def completeUnionSignForHistoricalIrregularity (contract consummation : Bool) : Bool :=
  contract && consummation
theorem the_joint_sign_requires_both_consent_and_consummation_and_neither_feature_alone
    (contract consummation : Bool) :
    completeUnionSignForHistoricalIrregularity contract consummation = true ↔
      contract = true ∧ consummation = true := by
  cases contract <;> cases consummation <;> decide

/-- ST Suppl. 66.2. The de facto union as a sign (objection 1). -/
theorem the_absence_of_a_true_sacrament_in_one_union_excludes_a_defective_sign_only_if_resemblance_is_ruled_out
    (E : Type)
    (attemptedUnion : E)
    (trueSacrament recognizableSign : E → Prop)
    (noSacrament : ¬ trueSacrament attemptedUnion)
    (assumedDependency : ∀ x, recognizableSign x → trueSacrament x)
    : ¬ recognizableSign attemptedUnion := fun h => noSacrament (assumedDependency attemptedUnion h)

/-- ST Suppl. 66.2. The objection’s classification as fornication or adultery (objection 2). -/
theorem the_same_moral_description_does_not_require_the_same_historical_irregularity_if_one_case_has_a_further_contractual_feature
    (E : Type)
    (contracted withoutContract : E)
    (morallyWrong hasContractualResemblance : E → Prop)
    (bothWrong : morallyWrong contracted ∧ morallyWrong withoutContract)
    (distinctCase : hasContractualResemblance contracted ∧ ¬ hasContractualResemblance withoutContract)
    : (morallyWrong contracted ∧ morallyWrong withoutContract) ∧ contracted ≠ withoutContract := ⟨bothWrong, fun h => distinctCase.2 (h ▸ distinctCase.1)⟩

/-- ST Suppl. 66.2. A contract whose first sign was never completed (objection 3). -/
theorem two_contracts_with_only_one_consummated_do_not_yet_supply_two_completed_unions_for_the_irregularity
    (E : Type)
    (first second : E)
    (contracted consummated : E → Prop)
    (twoContracts : contracted first ∧ contracted second)
    (oneIncomplete : ¬ consummated first)
    (otherCompleted : consummated second)
    : (contracted first ∧ contracted second) ∧ ¬ (consummated first ∧ consummated second) ∧ consummated second := ⟨twoContracts, fun h => oneIncomplete h.1, otherCompleted⟩

/-- ST Suppl. 66.2. The distinction carried by a de facto contract (reply 1). -/
theorem a_resemblance_can_be_present_in_the_attempted_marriage_and_absent_in_another_nonmarital_case_although_neither_is_a_true_sacrament
    (E : Type)
    (attempted other : E)
    (trueSacrament resemblesSacrament : E → Prop)
    (attemptedCase : ¬ trueSacrament attempted ∧ resemblesSacrament attempted)
    (otherCase : ¬ trueSacrament other ∧ ¬ resemblesSacrament other)
    : (¬ trueSacrament attempted ∧ ¬ trueSacrament other) ∧ attempted ≠ other := ⟨⟨attemptedCase.1, otherCase.1⟩, fun h => otherCase.2 (h ▸ attemptedCase.2)⟩

/-- ST Suppl. 66.2. The new fact after a judicial return (reply 3). -/
theorem completion_of_the_former_contract_changes_the_joint_sign_although_its_contract_was_already_present
    (before after : Bool)
    (notYet : before = false)
    (laterCompleted : after = true)
    : completeUnionSignForHistoricalIrregularity true before = false ∧ completeUnionSignForHistoricalIrregularity true after = true := by simp [notYet, laterCompleted, completeUnionSignForHistoricalIrregularity]

end Aquinas.Supplement
