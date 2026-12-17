import Scholasticism.Aquinas.SupplementSatisfactionJustice

namespace Aquinas.Supplement

/-- ST Suppl. 13.1. Magnitude of an offense against God (objection 1). -/
theorem finite_works_cannot_meet_a_demand_exceeding_every_finite_measure
    (E : Type)
    (size : E → Nat)
    (meetsDemand : E → Prop)
    (requiredAbove : Nat → Prop)
    (infiniteOffense : ∀ n, requiredAbove n)
    (equalityRequirement : ∀ x, requiredAbove (size x) → ¬ meetsDemand x)
    : ¬ (∃ x, meetsDemand x) := fun ⟨x, h⟩ => equalityRequirement x (infiniteOffense (size x)) h

/-- ST Suppl. 13.1. The property of a servant (objection 2). -/
theorem a_servants_inability_to_give_back_depends_on_the_absence_of_any_disposable_act
    (E : Type)
    (disposable compensates : E → Prop)
    (servitude : ∀ x, ¬ disposable x)
    (recompense : ∀ x, compensates x → disposable x)
    : ¬ (∃ x, compensates x) := fun ⟨x, h⟩ => servitude x (recompense x h)

/-- ST Suppl. 13.1. Two debts measured in one currency (objection 3). -/
theorem a_budget_short_of_its_first_debt_is_short_of_the_combined_debts
    (resources firstDebt furtherDebt : Nat)
    (inadequate : resources < firstDebt)
    : resources < firstDebt + furtherDebt := Nat.lt_of_lt_of_le inadequate (Nat.le_add_right firstDebt furtherDebt)

/-- ST Suppl. 13.1. The identity of lost time (objection 4). -/
theorem later_service_cannot_restore_the_numerical_identity_of_a_lost_hour
    (missed presentHour : Nat)
    (past : missed < presentHour)
    : missed ≠ presentHour := Nat.ne_of_lt past

/-- ST Suppl. 13.1. From inherited sin to personal sin (objection 5). -/
theorem guilt_order_transfers_an_impossibility_only_if_reparability_follows_that_order
    (E : Type)
    (original personal : E)
    (canRepair : E → Prop)
    (lessPersonalGuilt : E → E → Prop)
    (less : lessPersonalGuilt original personal)
    (none : ¬ canRepair original)
    (monotonicity : ∀ x y, lessPersonalGuilt x y → canRepair y → canRepair x)
    : ¬ canRepair personal := fun h => none (monotonicity original personal less h)

/-- ST Suppl. 13.1. The command to bear fitting fruits (contrary argument 1). -/
theorem the_command_of_penitential_fruits_implies_their_possibility_under_jeromes_principle
    (E : Type)
    (penitentialFruits : E)
    (enjoined possible : E → Prop)
    (luke : enjoined penitentialFruits)
    (jerome : ∀ x, enjoined x → possible x)
    : ∃ x, enjoined x ∧ possible x := ⟨penitentialFruits, luke, jerome penitentialFruits luke⟩

/-- ST Suppl. 13.1. Comparison of merciful judges (contrary argument 2). -/
theorem acceptance_of_reparation_extends_to_the_more_merciful_judge_under_the_stated_rule
    (E F : Type)
    (human divineJudge : E)
    (work : F)
    (atLeastAsMerciful : E → E → Prop)
    (canAccept : E → F → Prop)
    (humanCase : canAccept human work)
    (mercy : atLeastAsMerciful divineJudge human)
    (comparison : ∀ x y w, atLeastAsMerciful x y → canAccept y w → canAccept x w)
    : canAccept divineJudge work := comparison divineJudge human work mercy humanCase

/-- ST Suppl. 13.1. Equality of suffering and pleasure (contrary argument 3). -/
theorem equal_penalty_and_pleasure_supply_a_candidate_under_the_reciprocity_criterion
    (E : Type)
    (costlyWork : E)
    (penalty : E → Nat)
    (pleasure : Nat)
    (qualifies : E → Prop)
    (equalMeasure : penalty costlyWork = pleasure)
    (reciprocity : ∀ x, penalty x = pleasure → qualifies x)
    : ∃ x, qualifies x := ⟨costlyWork, reciprocity costlyWork equalMeasure⟩

/-- ST Suppl. 13.1. Mercy and the merit of Christ (reply 1). -/
theorem grace_through_the_mediator_can_make_a_finite_offering_acceptable_as_reparation
    (E : Type)
    (work : E)
    (formedByGrace offeredThroughMediator accepted : E → Prop)
    (mediation : offeredThroughMediator work)
    (gift : ∀ x, offeredThroughMediator x → formedByGrace x)
    (mercy : ∀ x, formedByGrace x → accepted x)
    : accepted work := mercy work (gift work mediation)

/-- ST Suppl. 13.1. The gift of freedom (reply 2). -/
theorem divine_origin_and_free_disposal_can_belong_to_the_same_human_act
    (E : Type)
    (choice : E)
    (givenByGod underFreeDisposal : E → Prop)
    (gift : givenByGod choice)
    (dominion : underFreeDisposal choice)
    : ¬ (∀ x, givenByGod x → ¬ underFreeDisposal x) := fun h => h choice gift dominion

/-- ST Suppl. 13.1. What the precept requires (reply 3). -/
theorem capacity_beyond_the_commanded_measure_allows_an_additional_positive_offering
    (required freelyAdded : Nat)
    (positiveGift : 0 < freelyAdded)
    : required < required + freelyAdded := Nat.lt_add_of_pos_right positiveGift

/-- ST Suppl. 13.1. A later occasion for service (reply 4). -/
theorem a_later_reparative_act_does_not_require_identity_with_the_lost_time
    (pastTime laterTime : Nat)
    (replacesOmittedService : Nat → Nat → Prop)
    (later : pastTime < laterTime)
    (reparation : replacesOmittedService laterTime pastTime)
    : pastTime ≠ laterTime ∧ replacesOmittedService laterTime pastTime := ⟨Nat.ne_of_lt later, reparation⟩

/-- ST Suppl. 13.1. The scope of original injury (reply 5). -/
theorem personal_guilt_and_damage_to_a_common_nature_need_not_rank_two_faults_in_the_same_order
    (E : Type)
    (original personal : E)
    (guilt damageToNature : E → Nat)
    (personalGravity : guilt original < guilt personal)
    (commonScope : damageToNature personal < damageToNature original)
    : ¬ (∀ x y, guilt x < guilt y → damageToNature x ≤ damageToNature y) := fun h => (Nat.not_le_of_gt commonScope) (h original personal personalGravity)

/-- ST Suppl. 13.2. Rendering to each according to works (objection 1). -/
theorem personal_attribution_of_merit_would_exclude_transferred_payment_if_every_payment_were_the_recipients_merit
    (E : Type)
    (donor debtor : E)
    (meritsFor paysFor : E → E → Prop)
    (individual : ∀ x y, meritsFor x y → x = y)
    (separate : donor ≠ debtor)
    (bridge : ∀ x y, paysFor x y → meritsFor x y)
    : ¬ paysFor donor debtor := fun h => separate (individual donor debtor (bridge donor debtor h))

/-- ST Suppl. 13.2. The analogy with contrition and confession (objection 2). -/
theorem the_nontransferability_of_contrition_reaches_satisfaction_only_if_the_two_share_the_same_transfer_rule
    (E : Type)
    (donor debtor : E)
    (canBeContriteFor canSatisfyFor : E → E → Prop)
    (contrition : ¬ canBeContriteFor donor debtor)
    (assumedAnalogy : ∀ x y, canSatisfyFor x y → canBeContriteFor x y)
    : ¬ canSatisfyFor donor debtor := fun h => contrition (assumedAnalogy donor debtor h)

/-- ST Suppl. 13.2. Prayer for another and merit for oneself (objection 3). -/
theorem identifying_personal_merit_with_personal_debt_payment_would_double_credit_an_offering
    (E : Type)
    (work : E)
    (paysForNeighbor meritsForAgent paysForAgent : E → Prop)
    (transfer : paysForNeighbor work)
    (charity : meritsForAgent work)
    (proposedCredit : ∀ x, meritsForAgent x → paysForAgent x)
    : paysForNeighbor work ∧ paysForAgent work := ⟨transfer, proposedCredit work charity⟩

/-- ST Suppl. 13.2. The interval between pledge and payment (objection 4). -/
theorem treating_an_undertaking_as_discharge_would_release_the_debtor_even_with_payment_outstanding
    (E : Type)
    (debt : E)
    (assumedByAnother stillUnpaid released : E → Prop)
    (pledge : assumedByAnother debt)
    (balance : stillUnpaid debt)
    (immediateRelease : ∀ x, assumedByAnother x → released x)
    : released debt ∧ stillUnpaid debt := ⟨immediateRelease debt pledge, balance⟩

/-- ST Suppl. 13.2. Bearing another’s burdens (contrary argument 1). -/
theorem a_penitential_burden_falls_under_galatians_exhortation_on_the_reading_proposed
    (E : Type)
    (penance : E)
    (neighborsBurden mayBear : E → Prop)
    (burden : neighborsBurden penance)
    (galatians : ∀ x, neighborsBurden x → mayBear x)
    : mayBear penance := galatians penance burden

/-- ST Suppl. 13.2. Payment of a friend’s debt (contrary argument 2). -/
theorem charitable_payment_of_a_friends_debt_gives_the_human_instance_of_the_comparison
    (E : Type)
    (friendsDebt : E)
    (mayPayBeforeMen mayPayBeforeGod : E → Prop)
    (practice : mayPayBeforeMen friendsDebt)
    (comparison : ∀ x, mayPayBeforeMen x → mayPayBeforeGod x)
    : ∃ x, mayPayBeforeMen x ∧ mayPayBeforeGod x := ⟨friendsDebt, practice, comparison friendsDebt practice⟩

/-- ST Suppl. 13.2. Personal disposition and temporal debt (reply 1). -/
theorem a_better_disposed_debtor_with_a_larger_penalty_refutes_a_simple_disposition_measure_for_temporal_debt
    (E : Type)
    (better worse : E)
    (disposition temporalDebt : E → Nat)
    (superior : disposition worse < disposition better)
    (heavier : temporalDebt worse < temporalDebt better)
    : ¬ (∀ x y, disposition x < disposition y → temporalDebt y ≤ temporalDebt x) := fun h => Nat.not_le_of_gt heavier (h worse better superior)

/-- ST Suppl. 13.2. Receiving the sacrament in one’s own person (reply 2). -/
theorem grace_given_to_the_sacramental_recipient_excludes_receiving_that_sacrament_for_a_distinct_neighbor
    (E F : Type)
    (agent neighbor : E)
    (event : F)
    (receives derivesSacramentalGrace : E → F → Prop)
    (recipient : receives agent event)
    (personal : ∀ x y e, receives x e → derivesSacramentalGrace y e → x = y)
    (distinctPeople : agent ≠ neighbor)
    : ¬ derivesSacramentalGrace neighbor event := fun h => distinctPeople (personal agent neighbor event recipient h)

/-- ST Suppl. 13.2. One penalty and two debts (reply 3). -/
theorem the_amount_used_up_on_one_debt_cannot_cover_that_debt_plus_a_positive_second_debt
    (payment neighborsDebt ownDebt : Nat)
    (paid : payment = neighborsDebt)
    (ownPositive : 0 < ownDebt)
    : payment < neighborsDebt + ownDebt := paid ▸ Nat.lt_add_of_pos_right ownPositive

/-- ST Suppl. 13.2. The debtor and the defaulting guarantor (reply 4). -/
theorem breach_of_an_undertaking_and_commission_of_the_original_fault_have_distinct_grounds
    (E F : Type)
    (debtor guarantor : E)
    (offense omission : F)
    (liableFor : E → F → Prop)
    (original : liableFor debtor offense)
    (defaulted : liableFor guarantor omission)
    (difference : offense ≠ omission)
    : ∃ x y, x ≠ y ∧ liableFor debtor x ∧ liableFor guarantor y := ⟨offense, omission, difference, original, defaulted⟩

end Aquinas.Supplement
