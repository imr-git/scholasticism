import Scholasticism.Aquinas.SupplementAdoptiveHouseholdRelations

namespace Aquinas.Supplement

/-- ST Suppl. 58.1. A mutual commitment to continence (objection 1). -/
theorem a_marriage_in_which_the_act_is_freely_foregone_is_a_counterexample_to_requiring_actual_performance_at_formation
    (E : Type)
    (abstinentMarriage : E)
    (valid actuallyPerforms : E → Prop)
    (caseAtIssue : valid abstinentMarriage ∧ ¬ actuallyPerforms abstinentMarriage)
    : ¬ (∀ m, valid m → actuallyPerforms m) := fun h => caseAtIssue.2 (h abstinentMarriage caseAtIssue.1)

/-- ST Suppl. 58.1. Excessive heat and cold in medieval physiology (objection 2). -/
theorem the_symmetry_argument_between_heat_and_cold_requires_equal_impeding_effects_of_the_two_causes
    (E : Type)
    (excessiveHeat cold : E)
    (preventsAct isNamedImpediment : E → Prop)
    (comparison : preventsAct excessiveHeat ∧ preventsAct cold)
    (noSeparateListing : ¬ isNamedImpediment excessiveHeat)
    (equalStatus : ∀ x y, preventsAct x → preventsAct y → isNamedImpediment y → isNamedImpediment x)
    : ¬ isNamedImpediment cold := fun h => noSeparateListing (equalStatus excessiveHeat cold comparison.1 comparison.2 h)

/-- ST Suppl. 58.1. Age and an imprecise causal description (objection 3). -/
theorem the_older_persons_example_rejects_an_unqualified_bar_based_on_the_authors_humoral_description
    (E : Type)
    (older : E)
    (calledCold mayMarry : E → Prop)
    (exampleCase : calledCold older ∧ mayMarry older)
    : ¬ (∀ x, calledCold x → ¬ mayMarry x) := fun h => h older exampleCase.1 exampleCase.2

/-- ST Suppl. 58.1. The informed spouse (objection 4). -/
theorem a_known_factual_limitation_accepted_in_a_true_contract_refutes_automatic_invalidation_on_that_ground
    (E : Type)
    (union : E)
    (factuallyUnable valid : E → Prop)
    (informedCase : factuallyUnable union ∧ valid union)
    : ¬ (∀ x, factuallyUnable x → ¬ valid x) := fun h => h union informedCase.1 informedCase.2

/-- ST Suppl. 58.1. Relative and unconditional inability (objection 5). -/
theorem a_subject_capable_in_one_case_and_incapable_in_another_would_refute_a_universal_thesis_about_that_subject
    (E : Type)
    (first second : E)
    (canPerformWith : E → Prop)
    (differentCases : ¬ canPerformWith first ∧ canPerformWith second)
    : ¬ (∀ p, ¬ canPerformWith p) ∧ ¬ (∀ p, canPerformWith p) := ⟨fun h => h second differentCases.2, fun h => differentCases.1 (h first)⟩

/-- ST Suppl. 58.1. The proposed use of a common threshold (objection 6). -/
theorem a_comparison_of_temperature_between_the_sexes_can_transfer_marital_incapacity_only_on_an_identical_threshold
    (E : Type)
    (person comparison : E)
    (meetsThermalCondition mayMarry : E → Prop)
    (features : meetsThermalCondition person ∧ meetsThermalCondition comparison)
    (counterexample : mayMarry comparison)
    (commonCutoff : ∀ x y, meetsThermalCondition x → meetsThermalCondition y → mayMarry y → mayMarry x)
    : mayMarry person := commonCutoff person comparison features.1 features.2 counterexample

/-- ST Suppl. 58.1. The historical decretal on capacity (contrary argument 1). -/
theorem the_historical_decretal_treats_the_relevant_inability_as_a_ground_for_a_negative_capacity_judgment
    (E : Type)
    (person : E)
    (cannotGivePromisedPerformance fitToContract : E → Prop)
    (assumedDefect : cannotGivePromisedPerformance person)
    (decretal : ∀ x, cannotGivePromisedPerformance x → ¬ fitToContract x)
    : ¬ fitToContract person := decretal person assumedDefect

/-- ST Suppl. 58.1. A person cannot undertake the impossible (contrary argument 2). -/
theorem a_valid_undertaking_to_deliver_a_specific_performance_requires_that_performance_to_be_possible
    (E : Type)
    (person : E)
    (ableToPerform effectivelyUndertakes : E → Prop)
    (factualInability : ¬ ableToPerform person)
    (principle : ∀ x, effectivelyUndertakes x → ableToPerform x)
    : ¬ effectivelyUndertakes person := fun h => factualInability (principle person h)

inductive JudicialStateAfterCapacityInquiry where
  | noSeparationOnThisEvidence | separatedOnPresumption | firstReinstatedLaterUnionSetAside
def capacityJudgmentAtReview (elapsedYears : Nat) (sincereAttempt unionRemainedUnconsummated
    laterDisproof : Bool) : JudicialStateAfterCapacityInquiry :=
  if 3 ≤ elapsedYears ∧ sincereAttempt = true ∧ unionRemainedUnconsummated = true then
    if laterDisproof then .firstReinstatedLaterUnionSetAside else .separatedOnPresumption
  else .noSeparationOnThisEvidence
theorem a_later_counterexample_can_reverse_the_three_year_presumption_and_restore_the_first_marriage_in_the_historical_procedure :
    capacityJudgmentAtReview 2 true true false = .noSeparationOnThisEvidence ∧
    capacityJudgmentAtReview 3 false true false = .noSeparationOnThisEvidence ∧
    capacityJudgmentAtReview 3 true true false = .separatedOnPresumption ∧
    (∀ years, 3 ≤ years → capacityJudgmentAtReview years true true true = .firstReinstatedLaterUnionSetAside) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro years enough
  simp [capacityJudgmentAtReview, enough]

/-- ST Suppl. 58.1. The distinction between act and power (reply 1). -/
theorem a_present_capacity_can_be_conveyed_without_its_present_exercise
    (E : Type)
    (spouses : E)
    (hasCapacity exercises givesConsent owesRight : E → Prop)
    (caseAtIssue : hasCapacity spouses ∧ ¬ exercises spouses)
    (mutualConsent : givesConsent spouses)
    (conveyance : ∀ x, givesConsent x → hasCapacity x → owesRight x)
    : owesRight spouses ∧ ¬ exercises spouses := ⟨conveyance spouses mutualConsent caseAtIssue.1, caseAtIssue.2⟩

/-- ST Suppl. 58.1. A less common cause under the same evidentiary rule (reply 2). -/
theorem a_less_frequent_cause_is_not_exempt_from_the_historical_presumption_when_the_same_evidential_condition_holds
    (years : Nat)
    (consideredPersistent : Nat → Prop)
    (period : 3 ≤ years)
    (historicalTest : ∀ t, 3 ≤ t → consideredPersistent t)
    : consideredPersistent years := historicalTest years period

/-- ST Suppl. 58.1. The two capacities in the reply about age (reply 3). -/
theorem lack_of_procreative_capacity_does_not_logically_remove_the_distinct_other_capacity_in_the_case_of_older_spouses
    (E : Type)
    (person : E)
    (capableOfGeneration capableOfMaritalAct : E → Prop)
    (caseAtIssue : ¬ capableOfGeneration person ∧ capableOfMaritalAct person)
    : ¬ (∀ x, capableOfMaritalAct x → capableOfGeneration x) := fun h => caseAtIssue.1 (h person caseAtIssue.2)

inductive CapacityDefectInContract where | legalInability | factualInability
def contractStandsOnThisGround : CapacityDefectInContract → Bool → Bool
  | .legalInability, _ => false
  | .factualInability, otherPartyKnows => otherPartyKnows
theorem known_and_unknown_factual_incapacity_differ_while_the_texts_legal_incapacity_bars_in_both_cases :
    (∀ known, contractStandsOnThisGround .legalInability known = false) ∧
    contractStandsOnThisGround .factualInability true = true ∧
    contractStandsOnThisGround .factualInability false = false := ⟨fun _ => rfl, rfl, rfl⟩

/-- ST Suppl. 58.1. A potential counterexample to an unconditional defect (reply 5). -/
theorem a_genuinely_pair_specific_difference_excludes_an_unrestricted_natural_incapacity_as_the_source_defines_it
    (E : Type)
    (first second : E)
    (canPerformWith : E → Prop)
    (permanentUnconditionalDefect : Prop)
    (cases : ¬ canPerformWith first ∧ canPerformWith second)
    (sourceDefinition : permanentUnconditionalDefect → ∀ p, ¬ canPerformWith p)
    : ¬ permanentUnconditionalDefect := fun h => sourceDefinition h second cases.2

/-- ST Suppl. 58.1. A common assessment with different supposed causes (reply 6). -/
theorem the_same_marital_criterion_can_apply_to_different_bodily_conditions_as_classified_in_the_historical_source
    (E : Type)
    (first second : E)
    (enduringInability judgedOnThisGround : E → Prop)
    (differentCases : enduringInability first ∧ enduringInability second)
    (uniformCriterion : ∀ x, enduringInability x → judgedOnThisGround x)
    : judgedOnThisGround first ∧ judgedOnThisGround second := ⟨uniformCriterion first differentCases.1, uniformCriterion second differentCases.2⟩

end Aquinas.Supplement
