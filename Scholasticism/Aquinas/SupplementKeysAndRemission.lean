import Scholasticism.Aquinas.SupplementKeysAndAuthority

namespace Aquinas.Supplement

/-- ST Suppl. 18.1. The force of John’s commission (objection 1). -/
theorem new_and_old_ministries_cannot_be_equivalent_if_one_has_an_instrumental_power_the_other_lacks
    (E : Type)
    (oldMinister newMinister : E)
    (canDoMoreThanDeclare : E → Prop)
    (newTestament : canDoMoreThanDeclare newMinister)
    (oldTestament : ¬ canDoMoreThanDeclare oldMinister)
    : newMinister ≠ oldMinister := fun h => oldTestament (h ▸ newTestament)

/-- ST Suppl. 18.1. The effect to which the sacrament is ordered (objection 2). -/
theorem the_minister_of_a_sacrament_ordered_to_guilt_operates_toward_that_end_on_the_ministerial_principle
    (E F : Type)
    (priest : E)
    (penance : F)
    (administers cooperatesTowardRemission : E → F → Prop)
    (confersGraceAgainstGuilt : F → Prop)
    (ministry : administers priest penance)
    (sacramentalEffect : confersGraceAgainstGuilt penance)
    (instrument : ∀ x s, administers x s → confersGraceAgainstGuilt s → cooperatesTowardRemission x s)
    : cooperatesTowardRemission priest penance := instrument priest penance ministry sacramentalEffect

/-- ST Suppl. 18.1. Baptismal water and the consecrated minister (objection 3). -/
theorem an_a_fortiori_comparison_with_baptismal_water_requires_a_shared_order_to_cleansing
    (E : Type)
    (water priest : E)
    (consecrationalPower : E → Nat)
    (servesCleansing : E → Prop)
    (waterEffect : servesCleansing water)
    (higher : consecrationalPower water ≤ consecrationalPower priest)
    (comparison : ∀ x y, consecrationalPower x ≤ consecrationalPower y → servesCleansing x → servesCleansing y)
    : servesCleansing priest := comparison water priest higher waterEffect

/-- ST Suppl. 18.1. The power retained by God (contrary argument 1). -/
theorem the_masters_reservation_of_interior_cleansing_excludes_direct_remission_by_a_minister
    (E : Type)
    (minister : E)
    (inwardlyCleanses directlyRemits : E → Prop)
    (reserved : ¬ inwardlyCleanses minister)
    (directEffect : ∀ x, directlyRemits x → inwardlyCleanses x)
    : ¬ directlyRemits minister := fun h => reserved (directEffect minister h)

/-- ST Suppl. 18.1. The giver of the Holy Spirit (contrary argument 2). -/
theorem reserving_the_gift_of_the_spirit_excludes_remission_in_the_givers_own_power
    (E : Type)
    (priest : E)
    (givesSpirit directlyRemits : E → Prop)
    (master : ¬ givesSpirit priest)
    (grace : ∀ x, directlyRemits x → givesSpirit x)
    : ¬ directlyRemits priest := fun h => master (grace priest h)

/-- ST Suppl. 18.1. Three ways to show God’s action (reply 1). -/
theorem present_signification_and_dispositive_cooperation_distinguish_the_three_accounts_of_showing
    (E : Type)
    (futureSign presentSign instrumentalSign : E)
    (signifiesNow disposes : E → Prop)
    (promiseOnly : ¬ signifiesNow futureSign)
    (signifiesOnly : signifiesNow presentSign ∧ ¬ disposes presentSign)
    (instrument : signifiesNow instrumentalSign ∧ disposes instrumentalSign)
    : futureSign ≠ presentSign ∧ futureSign ≠ instrumentalSign ∧ presentSign ≠ instrumentalSign := ⟨fun h => promiseOnly (h ▸ signifiesOnly.1), fun h => promiseOnly (h ▸ instrument.1), fun h => signifiesOnly.2 (h ▸ instrument.2)⟩

/-- ST Suppl. 18.1. Disposing and directly effecting (reply 2). -/
theorem preparing_for_grace_and_creating_grace_are_distinct_for_baptism_and_penance
    (E : Type)
    (baptism penance : E)
    (disposesForGrace createsGrace : E → Prop)
    (preparation : disposesForGrace baptism ∧ disposesForGrace penance)
    (divinePrerogative : ¬ createsGrace baptism ∧ ¬ createsGrace penance)
    : ¬ (∀ x, disposesForGrace x → createsGrace x) ∧ disposesForGrace penance ∧ ¬ createsGrace penance := ⟨fun h => divinePrerogative.1 (h baptism preparation.1), preparation.2, divinePrerogative.2⟩

/-- ST Suppl. 18.2. An outstanding temporal balance (objection 1). -/
theorem an_outstanding_balance_disproves_total_remission_but_does_not_disprove_any_reduction
    (initial remaining : Nat)
    (positive : 0 < remaining)
    (reduced : remaining < initial)
    : remaining ≠ 0 ∧ remaining ≠ initial := ⟨(Nat.ne_of_gt positive), Nat.ne_of_lt reduced⟩

/-- ST Suppl. 18.2. A debt fixed by justice (objection 2). -/
theorem a_determination_of_justice_would_exclude_all_remission_only_if_no_just_satisfaction_could_be_applied
    (E : Type)
    (debt : E)
    (determinedByJustice canBeRemitted : E → Prop)
    (assessment : determinedByJustice debt)
    (immutability : ∀ x, determinedByJustice x → ¬ canBeRemitted x)
    : ¬ canBeRemitted debt := immutability debt assessment

/-- ST Suppl. 18.2. Applying one absolute amount to debts of every size (objection 3). -/
theorem a_fixed_credit_no_smaller_than_the_smaller_debt_would_discharge_that_debt
    (smallerDebt fixedCredit : Nat)
    (withinCredit : smallerDebt ≤ fixedCredit)
    : smallerDebt - fixedCredit = 0 := Nat.sub_eq_zero_of_le withinCredit

/-- ST Suppl. 18.2. Iterating absolution (objection 4). -/
theorem two_equal_credits_can_exhaust_a_debt_that_equals_twice_the_credit
    (balance credit : Nat)
    (size : balance = credit + credit)
    : (balance - credit) - credit = 0 := by
  rw [size, Nat.add_sub_cancel]
  exact Nat.sub_self credit

/-- ST Suppl. 18.2. Binding and releasing a temporal penalty (contrary argument 1). -/
theorem a_power_with_corresponding_acts_of_binding_and_loosening_can_release_as_well_as_impose_a_penalty
    (E F : Type)
    (priest : E)
    (penalty : F)
    (mayBindTo mayLoosenFrom : E → F → Prop)
    (imposition : mayBindTo priest penalty)
    (dualActs : ∀ x p, mayBindTo x p → mayLoosenFrom x p)
    : mayLoosenFrom priest penalty := dualActs priest penalty imposition

/-- ST Suppl. 18.2. Preserving a sense for the Gospel commission (contrary argument 2). -/
theorem excluding_direct_remission_of_guilt_and_eternal_penalty_leaves_temporal_penalty_if_the_three_are_exhaustive
    (E : Type)
    (priest : E)
    (remitsGuilt remitsEternal remitsTemporal : E → Prop)
    (evangelicalRemission : remitsGuilt priest ∨ remitsEternal priest ∨ remitsTemporal priest)
    (excluded : ¬ remitsGuilt priest ∧ ¬ remitsEternal priest)
    : remitsTemporal priest := (evangelicalRemission.resolve_left excluded.1).resolve_left excluded.2

/-- ST Suppl. 18.2. What it means to remit a part (reply 1). -/
theorem positive_credit_and_a_positive_remainder_express_partial_remission_in_one_balance
    (remitted residual : Nat)
    (remission : 0 < remitted)
    (obligation : 0 < residual)
    : 0 < residual ∧ residual < residual + remitted := ⟨obligation, Nat.lt_add_of_pos_right remission⟩

/-- ST Suppl. 18.2. The satisfaction of Christ applied (reply 2). -/
theorem sufficient_satisfaction_can_cover_the_applied_share_of_a_penitents_debt
    (applied debt satisfaction : Nat)
    (withinDebt : applied ≤ debt)
    (passionSufficient : debt ≤ satisfaction)
    : applied ≤ satisfaction := Nat.le_trans withinDebt passionSufficient

/-- ST Suppl. 18.2. Proportion and a remaining medicinal penalty (reply 3). -/
theorem positive_remainders_are_compatible_with_larger_absolute_reductions_for_larger_debts
    (smallShare largeShare : Nat)
    (positive : 0 < smallShare)
    (larger : smallShare < largeShare)
    : smallShare < largeShare ∧ (smallShare + smallShare) - smallShare = smallShare ∧ (largeShare + largeShare) - largeShare = largeShare ∧ 0 < smallShare := ⟨larger, Nat.add_sub_cancel _ _, Nat.add_sub_cancel _ _, positive⟩

/-- ST Suppl. 18.2. What a repeated absolution can add (reply 4). -/
theorem a_second_increase_in_grace_can_reduce_the_remaining_impurity_and_purificatory_debt
    (E : Type)
    (afterFirst afterSecond : E)
    (grace remainingImpurity due : E → Nat)
    (growth : grace afterFirst < grace afterSecond)
    (cleansing : ∀ x y, grace x < grace y → remainingImpurity y < remainingImpurity x)
    (measure : ∀ x y, remainingImpurity x < remainingImpurity y → due x < due y)
    : due afterSecond < due afterFirst := measure afterSecond afterFirst (cleansing afterFirst afterSecond growth)

end Aquinas.Supplement
