import Scholasticism.Aquinas.ExtremeNeedCivilTitleAndPublicRestitutionDisputed

namespace Aquinas.ComparisonOfLossShameAndPersonalInjuryDisputed

/-- II-II.66.9, arg. 1. The objection treats fraud as a further disvalue in theft and compares otherwise equal property losses. Its calculation is correct under that restricted comparison. -/
theorem the_objection_from_fraud_compares_the_same_property_loss_with_and_without_an_additional_wrong
    (loss fraud : Nat)
    (addedWrong : 0 < fraud) :
    loss < loss + fraud := by omega

/-- II-II.66.9, arg. 2. The objection combines social shame about theft with a proposed order-preserving relation between felt shame and turpitude. -/
theorem the_objection_from_shame_needs_shame_to_rank_actions_in_the_same_order_as_moral_gravity
    {A : Type}
    (shame gravity : A → Nat)
    (theft robbery : A)
    (observed : shame robbery < shame theft)
    (proposedMeasure : ∀ a b, shame a < shame b → gravity a < gravity b) :
    gravity robbery < gravity theft := proposedMeasure robbery theft observed

/-- II-II.66.9, arg. 3. The objection moves from the greater range of possible victims to greater gravity. The theorem displays that extra evaluative premise. -/
theorem ranking_by_the_number_who_could_be_affected_requires_a_principle_linking_reach_to_gravity
    {A : Type}
    (reach gravity : A → Nat)
    (theft robbery : A)
    (possibleRange : reach robbery < reach theft)
    (comparison : ∀ a b, reach a < reach b → gravity a < gravity b) :
    gravity robbery < gravity theft := comparison robbery theft possibleRange

/-- II-II.66.9, s. c.. The contrary appeals to a heavier legal penalty for robbery. Its evidential conclusion concerns the civil comparison as cited. -/
theorem the_legal_schedule_is_a_witness_to_how_the_civil_law_ranked_the_two_offenses
    {A : Type}
    (penalty : A → Nat)
    (heavierLegalJudgment : A → A → Prop)
    (theft robbery : A)
    (legalSchedule : penalty theft < penalty robbery)
    (interpretation : ∀ a b, penalty a < penalty b → heavierLegalJudgment b a) :
    heavierLegalJudgment robbery theft := interpretation theft robbery legalSchedule

/-- II-II.66.9, ad 1. The first reply expressly refers back to the body. Under the body’s evaluative premise that personal injury outweighs fraud, adding an equal loss to each keeps the comparison. -/
theorem when_the_added_personal_injury_outweighs_fraud_a_common_property_loss_preserves_that_comparison
    (propertyLoss fraud injury : Nat)
    (relativeGravity : fraud < injury) :
    propertyLoss + fraud < propertyLoss + injury := by omega

/-- II-II.66.9, ad 2. Aquinas says attachment to outward displays can cause people to feel less shame about a graver wrong. That case refutes shame as an invariably reliable measure. -/
theorem social_admiration_can_reverse_the_order_of_felt_shame_relative_to_moral_gravity
    {A : Type}
    (shame gravity : A → Nat)
    (one other : A)
    (felt : shame one < shame other)
    (judgment : gravity other < gravity one) :
    ¬ (∀ a b, shame a < shame b → gravity a < gravity b) := fun h => Nat.lt_asymm judgment (h one other felt)

/-- II-II.66.9, ad 3. Reach and individual severity are distinct quantities. -/
theorem the_number_of_possible_sufferers_and_the_severity_of_one_injury_can_rank_cases_in_opposite_orders :
    ∃ broad narrow : Nat × Nat, narrow.1 < broad.1 ∧ broad.2 < narrow.2 :=
  ⟨(2, 1), (1, 2), by decide, by decide⟩

end Aquinas.ComparisonOfLossShameAndPersonalInjuryDisputed
