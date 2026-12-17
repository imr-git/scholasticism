import Scholasticism.Aquinas.SupplementBetrothalAndConditions

namespace Aquinas.Supplement

/-- ST Suppl. 43.2. Who acts when parents make an arrangement? (objection 1). -/
theorem a_third_partys_arrangement_dispenses_with_personal_discretion_only_if_it_already_binds_without_ratification
    (E : Type)
    (child : E)
    (arrangedByOthers bindingWithoutAssent : E → Prop)
    (arrangement : arrangedByOthers child)
    (objectionRule : ∀ x, arrangedByOthers x → bindingWithoutAssent x)
    : bindingWithoutAssent child := objectionRule child arrangement

/-- ST Suppl. 43.2. Gregory’s example of a child (objection 2). -/
theorem accountability_for_a_present_act_entails_capacity_to_promise_only_if_the_two_have_the_same_requirement
    (E : Type)
    (child : E)
    (canAnswerForPresent canPledgeFuture : E → Prop)
    (gregorysCase : canAnswerForPresent child)
    (allegedEquality : ∀ x, canAnswerForPresent x → canPledgeFuture x)
    : canPledgeFuture child := allegedEquality child gregorysCase

/-- ST Suppl. 43.2. The historical distinction between two thresholds (objection 3). -/
theorem different_marital_age_thresholds_require_different_betrothal_thresholds_only_if_they_track_the_same_capacity
    (E : Type)
    (first second : E)
    (ageForMarriage ageForBetrothal : E → Nat)
    (firstThresholds : ageForMarriage first ≠ ageForMarriage second)
    (dependence : ∀ x y, ageForBetrothal x = ageForBetrothal y → ageForMarriage x = ageForMarriage y)
    : ageForBetrothal first ≠ ageForBetrothal second := fun h => firstThresholds (dependence first second h)

/-- ST Suppl. 43.2. Apparent approval (objection 4). -/
theorem an_expression_of_liking_is_enough_only_if_it_establishes_the_relevant_understanding_of_a_future_promise
    (E : Type)
    (child : E)
    (showsLiking understandsFuture capable : E → Prop)
    (observed : showsLiking child)
    (interpretation : ∀ x, showsLiking x → understandsFuture x)
    (sufficiency : ∀ x, understandsFuture x → capable x)
    : capable child := sufficiency child (interpretation child observed)

/-- ST Suppl. 43.2. At which point did the promise take effect? (objection 5). -/
theorem the_elimination_argument_for_an_earlier_contract_requires_excluding_later_ratification_as_a_third_explanation
    (E : Type)
    (earlierContract laterAct : E)
    (sourceOfBinding : E → Prop)
    (effect : sourceOfBinding earlierContract ∨ sourceOfBinding laterAct)
    (laterIntention : ¬ sourceOfBinding laterAct)
    : sourceOfBinding earlierContract := effect.elim id (fun h => False.elim (laterIntention h))

/-- ST Suppl. 43.2. Two people pulling one boat (objection 6). -/
theorem one_persons_surplus_supplies_anothers_deficit_under_an_aggregate_test_of_capacity
    (E : Type)
    (younger older : E)
    (units : E → Nat)
    (requiredForJointTask : Nat)
    (youngerContribution : units younger = 0)
    (olderContribution : requiredForJointTask ≤ units older)
    : requiredForJointTask ≤ units younger + units older := by simpa [youngerContribution] using olderContribution

/-- ST Suppl. 43.2. Proximity to a threshold (objection 7). -/
theorem an_exception_near_an_age_threshold_transfers_to_a_different_contract_only_if_their_exception_rules_agree
    (E : Type)
    (presentMarriage betrothal : E)
    (nearThresholdAcceptable : E → Prop)
    (marriageCase : nearThresholdAcceptable presentMarriage)
    (analogy : nearThresholdAcceptable presentMarriage → nearThresholdAcceptable betrothal)
    : nearThresholdAcceptable betrothal := analogy marriageCase

inductive HistoricalCapacityTask where
  | futurePromise | lastingPersonalCommitment | otherAffairs | disposalOfProperty
  deriving DecidableEq

def historicalCapacityThreshold : HistoricalCapacityTask → Nat
  | .futurePromise => 7
  | .lastingPersonalCommitment => 14
  | .otherAffairs => 21
  | .disposalOfProperty => 25

def meetsHistoricalThreshold (age : Nat) (task : HistoricalCapacityTask) : Prop :=
  historicalCapacityThreshold task ≤ age

theorem the_four_benchmarks_of_capacity_in_the_historical_scheme_distinguish_promise_personal_commitment_other_affairs_and_property
    (age : Nat) :
    (meetsHistoricalThreshold age .disposalOfProperty → meetsHistoricalThreshold age .otherAffairs) ∧
    (meetsHistoricalThreshold age .otherAffairs → meetsHistoricalThreshold age .lastingPersonalCommitment) ∧
    (meetsHistoricalThreshold age .lastingPersonalCommitment → meetsHistoricalThreshold age .futurePromise) ∧
    (meetsHistoricalThreshold 7 .futurePromise ∧ ¬ meetsHistoricalThreshold 7 .lastingPersonalCommitment) := by
  exact ⟨fun h => Nat.le_trans (by decide : 21 ≤ 25) h,
    fun h => Nat.le_trans (by decide : 14 ≤ 21) h,
    fun h => Nat.le_trans (by decide : 7 ≤ 14) h, Nat.le_refl 7, (by decide : ¬ 14 ≤ 7)⟩

/-- ST Suppl. 43.2. Ratification of what others arranged (reply 1). -/
theorem the_objection_of_either_party_blocks_a_parental_arrangement_under_the_authors_ratification_rule
    (E : Type)
    (leftParty rightParty : E)
    (objectsAtMaturity : E → Prop)
    (effectiveRatification : Prop)
    (refusal : objectsAtMaturity leftParty ∨ objectsAtMaturity rightParty)
    (requiresBoth : effectiveRatification → ¬ objectsAtMaturity leftParty ∧ ¬ objectsAtMaturity rightParty)
    : ¬ effectiveRatification := fun h => refusal.elim (requiresBoth h).1 (requiresBoth h).2

/-- ST Suppl. 43.2. Present consent and foresight (reply 2). -/
theorem capacity_for_a_present_judgment_can_precede_the_threshold_for_undertaking_a_future_obligation
    (E : Type)
    (child : E)
    (judgmentLevel : E → Nat)
    (presentThreshold futureThreshold : Nat)
    (presentCapacity : presentThreshold ≤ judgmentLevel child)
    (greaterDemand : judgmentLevel child < futureThreshold)
    : presentThreshold ≤ judgmentLevel child ∧ ¬ futureThreshold ≤ judgmentLevel child := ⟨presentCapacity, Nat.not_le_of_gt greaterDemand⟩

/-- ST Suppl. 43.2. Different qualifications for the two institutions (reply 3). -/
theorem equal_thresholds_for_discretion_can_coexist_with_unequal_thresholds_for_a_compound_requirement
    (E : Type)
    (first second : E)
    (discretion bodilyThreshold : E → Nat)
    (shared : discretion first = discretion second)
    (physicalRequirement : bodilyThreshold first ≠ bodilyThreshold second)
    (governing : discretion first ≤ bodilyThreshold first ∧ discretion second ≤ bodilyThreshold second)
    : discretion first = discretion second ∧ max (discretion first) (bodilyThreshold first) ≠ max (discretion second) (bodilyThreshold second) := ⟨shared, by simpa [Nat.max_eq_right governing.1, Nat.max_eq_right governing.2] using physicalRequirement⟩

/-- ST Suppl. 43.2. Liking and considered assent (reply 4). -/
theorem a_sign_of_liking_without_sufficient_judgment_is_a_counterexample_to_liking_as_a_test_of_capacity
    (E : Type)
    (child : E)
    (showsLiking sufficientJudgment capable : E → Prop)
    (appearance : showsLiking child)
    (judgmentAbsent : ¬ sufficientJudgment child)
    (requirement : ∀ x, capable x → sufficientJudgment x)
    : ¬ (∀ x, showsLiking x → capable x) := fun h => judgmentAbsent (requirement child (h child appearance))

/-- ST Suppl. 43.2. Later confirmation of an earlier promise (reply 5). -/
theorem a_later_expression_can_ratify_an_earlier_promise_while_failing_to_constitute_the_present_marriage_it_aimed_at
    (E : Type)
    (laterExpression : E)
    (ratifiesEarlier makesPresentMarriage givesPriorPromiseForce : E → Prop)
    (ratification : ratifiesEarlier laterExpression)
    (limit : ¬ makesPresentMarriage laterExpression)
    (confirmation : ∀ e, ratifiesEarlier e → givesPriorPromiseForce e)
    : givesPriorPromiseForce laterExpression ∧ ¬ makesPresentMarriage laterExpression := ⟨confirmation laterExpression ratification, limit⟩

/-- ST Suppl. 43.2. Two separately acting parties (reply 6). -/
theorem a_requirement_on_both_participants_excludes_substitution_of_the_others_surplus_capacity
    (E : Type)
    (first second : E)
    (sufficient : E → Prop)
    (binding : E → E → Prop)
    (unequal : sufficient first ∧ ¬ sufficient second)
    (twoParties : ∀ x y, binding x y → sufficient x ∧ sufficient y)
    : sufficient first ∧ ¬ binding first second := ⟨unequal.1, fun h => unequal.2 (twoParties first second h).2⟩

/-- ST Suppl. 43.2. Assessing proximity to the customary age (reply 7). -/
theorem different_individual_capacity_at_equal_distance_from_a_benchmark_precludes_a_purely_fixed_nearness_test
    (E : Type)
    (first second : E)
    (monthsShort : E → Nat)
    (developedDiscretion : E → Prop)
    (sameDistance : monthsShort first = monthsShort second)
    (diversity : developedDiscretion first ∧ ¬ developedDiscretion second)
    : ¬ (∀ x y, monthsShort x = monthsShort y → (developedDiscretion x ↔ developedDiscretion y)) := fun h => diversity.2 ((h first second sameDistance).mp diversity.1)

end Aquinas.Supplement
