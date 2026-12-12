import Scholasticism.Aquinas.ThePlanInTheMindAndTheOrderAmongItsInstruments

namespace Aquinas.Prima

/-- ST I. 116.3, arg. 1 Boethius on the center and the moving circle. -/
theorem the_different_positions_of_a_turning_ring_can_have_the_same_center
    (Time Point Place : Type)
    (first second : Time)
    (center ring : Point)
    (position : Point → Time → Place)
    (fixed : position center first = position center second)
    (turn : position ring first ≠ position ring second)
    : (position center first = position center second ∧ position ring first ≠ position ring second ∧ ring ≠ center) ∧ ¬ (∀ x, position x first ≠ position x second) := by
  exact ⟨⟨fixed,turn,fun eq => turn (eq ▸ fixed)⟩,fun all => all _ fixed⟩

/-- ST I. 116.3, arg. 2 Aristotle’s rule concerning what is in a moving subject. -/
theorem what_moves_with_a_bearer_can_change_position_while_its_ordering_relation_is_preserved
    (Time Place : Type)
    (before after : Time)
    (carrier carried : Time → Place)
    (arranged : Time → Prop)
    (inheres : ∀ t, carried t = carrier t)
    (motion : carrier before ≠ carrier after)
    (ordered : arranged before ∧ arranged after)
    : (carried before ≠ carried after ∧ arranged before ∧ arranged after) ∧ ¬ (carried before ≠ carried after → ¬ arranged after) := by
  have h : carried before ≠ carried after := fun eq => motion ((inheres _).symm.trans (eq.trans (inheres _)))
  exact ⟨⟨h,ordered⟩,fun transfer => transfer h ordered.2⟩

/-- ST I. 116.3, arg. 3 From an unfailing order to all outcomes being necessary. -/
theorem the_necessity_of_the_outcome_in_every_foreknown_case_would_require_foreknowledge_of_that_outcome_in_every_case_to_yield_absolute_necessity
    (Course : Type)
    (otherwise : Course)
    (known occurs : Course → Prop)
    (certainty : ∀ w, known w → occurs w)
    (alternative : ¬ occurs otherwise)
    : ((∀ w, known w) → (∀ w, occurs w)) ∧ ¬ (∀ w, known w) := by
  have whole := necessity_in_augustines_conditional_would_reach_each_salvation_absolutely_only_if_its_antecedent_were_also_necessary Course known occurs certainty
  exact ⟨whole,fun all => alternative (whole all otherwise)⟩

/-- ST I. 116.3, s. c. The immutable disposition in Boethius. -/
theorem boethiuss_unbroken_execution_rules_out_a_discrepancy_between_the_providential_plan_and_what_its_execution_produces
    (Time Effect : Type)
    (first second : Time)
    (plan result : Time → Effect)
    (order : ∀ t, result t = plan t)
    (same : plan first = plan second)
    : result first = result second ∧ ¬ (result first ≠ result second ∧ plan first = plan second) := by
  have eq := (order first).trans (same.trans (order second).symm)
  exact ⟨eq,fun h => h.1 eq⟩

/-- ST I. 116.3, co. Two proposed extremes and the condition retained. -/
theorem the_preservation_of_an_infallible_conditional_and_a_contingent_alternative_excludes_both_a_failed_plan_and_the_absolute_necessity_of_its_outcome
    (Course : Type)
    (actual other : Course)
    (foreknown occurs : Course → Prop)
    (certainty : ∀ w, foreknown w → occurs w)
    (plan : foreknown actual)
    (alternative : ¬ occurs other)
    : (occurs actual ∧ ¬ (∀ w, occurs w) ∧ ¬ foreknown other) ∧ ¬ (∃ w, foreknown w ∧ ¬ occurs w) := by
  have distinction := infallible_foreknowledge_imposes_only_conditional_necessity Course actual other foreknown occurs certainty plan alternative
  exact ⟨distinction,fun ⟨w,h,n⟩ => n (certainty _ h)⟩

/-- ST I. 116.3, co. The Egyptian astrologers in Nemesius. -/
theorem a_rite_that_could_avert_a_prediction_under_an_unchanged_configuration_would_refute_an_infallible_prediction_from_that_configuration
    (Course : Type)
    (ordinary ritual : Course)
    (forecast performed happens : Course → Prop)
    (same : forecast ordinary ∧ forecast ritual)
    (usual : happens ordinary)
    (petition : performed ritual)
    (proposed : ∀ w, performed w → ¬ happens w)
    : (happens ordinary ∧ ¬ happens ritual ∧ ordinary ≠ ritual) ∧ ¬ (∀ w, forecast w → happens w) := by
  have n := proposed _ petition
  exact ⟨⟨usual,n,fun eq => n (eq ▸ usual)⟩,fun predicts => n (predicts _ same.2)⟩

/-- ST I. 116.3, ad arg. A joint reply to the three objections. -/
theorem a_stable_rule_of_prediction_can_have_different_results_in_distinct_cases_when_the_cases_differ_in_what_is_predicted
    (Course : Type)
    (first second : Course)
    (predicted occurs : Course → Prop)
    (rule : ∀ w, predicted w ↔ occurs w)
    (yes : predicted first)
    (no : ¬ predicted second)
    : (occurs first ∧ ¬ occurs second ∧ first ≠ second) ∧ (∀ w, predicted w → occurs w) := by
  exact ⟨⟨(rule _).1 yes,fun h => no ((rule _).2 h),fun eq => no (eq ▸ yes)⟩,fun w => (rule w).1⟩

end Aquinas.Prima
