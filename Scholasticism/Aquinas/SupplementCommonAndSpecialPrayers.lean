import Scholasticism.Aquinas.SupplementBurialAndAllocation

namespace Aquinas.Supplement

/-- ST Suppl. 71.13. One lecture and several listeners (objection 1). -/
theorem another_listener_does_not_diminish_a_hearers_understanding_merely_by_hearing_the_same_lecture
    (E : Type)
    (one other lecture : E)
    (hears understands : E → E → Prop)
    (joint : hears one lecture ∧ hears other lecture)
    (firstUnderstands : understands one lecture)
    : ∃ instruction, hears one instruction ∧ hears other instruction ∧ understands one instruction := ⟨lecture, joint.1, joint.2, firstUnderstands⟩

/-- ST Suppl. 71.13. Additional prayers during a Mass for one person (objection 2). -/
theorem distinct_petitions_for_additional_persons_need_not_redirect_the_original_sacrificial_intention
    (E : Type)
    (mainAct addedPrayer named other : E)
    (directed : E → E → Prop)
    (original : directed mainAct named ∧ ¬ directed mainAct other)
    (added : directed addedPrayer other)
    : (∃ p, directed p other) ∧ ¬ directed mainAct other := ⟨⟨addedPrayer, added⟩, original.2⟩

/-- ST Suppl. 71.13. The divine power invoked by prayer (objection 3). -/
theorem equal_ease_for_the_divine_agent_does_not_entail_equal_allocation_of_a_finite_human_satisfaction
    (E : Type)
    (single several : E)
    (divineCapacity allottedShare : E → Nat)
    (unrestricted : divineCapacity single = divineCapacity several)
    (finite : allottedShare single ≠ allottedShare several)
    : ¬ (∀ x y, divineCapacity x = divineCapacity y → allottedShare x = allottedShare y) := fun h => finite (h single several unrestricted)

/-- ST Suppl. 71.13. The practice of particular Masses (contrary argument 1). -/
theorem the_apparent_pointlessness_of_a_special_mass_follows_only_if_the_shared_work_preserves_every_individual_effect
    (E : Type)
    (special common : E)
    (equalForEveryRecipient : E → E → Prop)
    (providesDistinctBenefit : E → Prop)
    (assumedEquality : equalForEveryRecipient special common)
    (dominance : equalForEveryRecipient special common → ¬ providesDistinctBenefit special)
    : ¬ providesDistinctBenefit special := dominance assumedEquality

/-- ST Suppl. 71.13. Finite efficacy under distribution (contrary argument 2). -/
theorem under_a_fixed_budget_a_positive_allocation_to_one_recipient_leaves_less_than_the_whole_for_another
    (whole first second : Nat)
    (bounded : first + second ≤ whole)
    (secondPositive : 0 < second)
    : first < whole := by omega

/-- ST Suppl. 71.13. When several people benefit from one act (co.). -/
theorem with_a_positive_second_share_the_first_recipient_gets_less_payment_while_shared_consolation_can_remain_undiminished
    (total firstCredit secondCredit : Nat)
    (firstConsoled secondConsoled : Prop)
    (bounded : firstCredit + secondCredit ≤ total)
    (positive : 0 < secondCredit)
    (shared : firstConsoled ∧ secondConsoled)
    : firstCredit < total ∧ firstConsoled ∧ secondConsoled := by
  constructor
  · omega
  · exact shared

/-- ST Suppl. 71.13. What the classroom analogy preserves (reply 1). -/
theorem receptivity_to_teaching_and_assignment_of_a_debt_can_vary_independently
    (E : Type)
    (one other : E)
    (abilityToLearn assignedPayment : E → Nat)
    (sameReceptivity : abilityToLearn one = abilityToLearn other)
    (differentAssignment : assignedPayment one ≠ assignedPayment other)
    : ¬ (∀ x y, abilityToLearn x = abilityToLearn y → assignedPayment x = assignedPayment y) := fun h => differentAssignment (h one other sameReceptivity)

/-- ST Suppl. 71.13. A named offering and added prayers (reply 2). -/
theorem a_distinct_prayer_for_others_can_keep_the_initial_payment_wholly_assigned_to_its_named_recipient
    (payment named other : Nat)
    (prayedForOther : Prop)
    (different : named ≠ other)
    (addedPrayer : prayedForOther)
    : paymentByDesignation payment named named = payment ∧ paymentByDesignation payment named other = 0 ∧ prayedForOther := by simp [paymentByDesignation, different, addedPrayer]

/-- ST Suppl. 71.13. The two sides of an act of petition (reply 3). -/
theorem unlimited_power_to_grant_still_allows_the_satisfactory_amount_of_the_petitioners_act_to_be_finite
    (capacity sharedCredit personalCredit : Nat)
    (capacityEnough : personalCredit ≤ capacity)
    (divided : sharedCredit < personalCredit)
    : sharedCredit < capacity ∧ sharedCredit ≠ personalCredit := by omega

/-- ST Suppl. 71.14. Two persons of equal prior desert (objection 1). -/
theorem equal_conditional_eligibility_does_not_require_equal_receipt_when_personally_directed_additional_help_differs
    (E : Type)
    (one other : E)
    (eligibility additionalHelp : E → Nat)
    (equalCapacity : eligibility one = eligibility other)
    (differingGifts : additionalHelp one ≠ additionalHelp other)
    : ¬ (∀ x y, eligibility x = eligibility y → additionalHelp x = additionalHelp y) := fun h => differingGifts (h one other equalCapacity)

/-- ST Suppl. 71.14. The Eucharist and the application of one offering (objection 2). -/
theorem the_eucharists_reference_to_christs_infinite_power_does_not_establish_complete_release_for_every_particular_application
    (E : Type)
    (offering : E)
    (signifiesInfinitePower paysEveryDebt : E → Prop)
    (qualification : signifiesInfinitePower offering ∧ ¬ paysEveryDebt offering)
    : ¬ (∀ x, signifiesInfinitePower x → paysEveryDebt x) := fun h => qualification.2 (h offering qualification.1)

/-- ST Suppl. 71.14. Two goods rather than a single good (contrary argument 1). -/
theorem a_genuinely_additional_positive_good_makes_the_combined_amount_exceed_the_common_amount
    (common extra : Nat)
    (extraGood : 0 < extra)
    : common < common + extra := by omega

def residualAtTime (initialDebt credit elapsed : Nat) : Nat :=
  initialDebt - (credit + elapsed)
theorem additional_assigned_credit_can_advance_the_date_of_full_release_without_increasing_the_fullness_of_the_final_discharge
    (debt common extra : Nat) (positive : 0 < extra)
    (stillOutstanding : common + extra ≤ debt) :
    debt - (common + extra) < debt - common ∧
    residualAtTime debt (common+extra) (debt-(common+extra)) = 0 ∧
    residualAtTime debt common (debt-common) = 0 := by
  unfold residualAtTime
  omega

/-- ST Suppl. 71.14. Eligibility under a condition (reply 1). -/
theorem conditional_eligibility_requires_an_actual_offering_before_the_particular_benefit_follows
    (E : Type)
    (person : E)
    (eligible actuallyOffered receives : E → Prop)
    (conditionalRule : ∀ p, eligible p → actuallyOffered p → receives p)
    (conditions : eligible person ∧ actuallyOffered person)
    : receives person := conditionalRule person conditions.1 conditions.2

/-- ST Suppl. 71.14. Power and the ordained effect of a sacrifice (reply 2). -/
theorem a_single_limited_credit_does_not_exhaust_a_larger_finite_debt_regardless_of_the_power_of_its_source
    (debt credit : Nat)
    (directedLimit : credit < debt)
    : 0 < debt - credit := by omega

end Aquinas.Supplement
