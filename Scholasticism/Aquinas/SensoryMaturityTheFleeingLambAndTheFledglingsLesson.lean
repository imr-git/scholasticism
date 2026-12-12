import Scholasticism.Aquinas.TheFirstTeachersLearningChildrenAndTheKnowledgeDueAtAnAge

namespace Aquinas.Prima

/-- ST I. 101.2, arg. 1 The scope of Wisdom’s statement. -/
theorem removing_a_corruptible_bodys_burden_does_not_remove_a_distinct_limit_from_the_age_of_the_organ
    (Stage : Type)
    (infancy : Stage)
    (burdens immature full : Stage → Prop)
    (integrity : ¬ burdens infancy)
    (organs : immature infancy)
    (limit : ∀ s, immature s → ¬ full s)
    : (¬ burdens infancy ∧ ¬ full infancy) ∧ ¬ (∀ s, ¬ burdens s → full s) := by
  have n := limit _ organs
  exact ⟨⟨integrity,n⟩,fun all => n (all _ integrity)⟩

/-- ST I. 101.2, arg. 2 One proficient act and an entire power. -/
theorem a_lambs_immediate_avoidance_of_a_wolf_measures_one_operation_and_cannot_set_the_timetable_for_full_human_judgment
    (Creature : Type)
    (lamb child : Creature)
    (small responds : Creature → Prop)
    (rank : Creature → Nat)
    (young : small lamb)
    (avoids : responds lamb)
    (higher : rank lamb < rank child)
    (stillDeveloping : ¬ responds child)
    : (responds lamb ∧ ¬ responds child) ∧ ¬ (∀ x y, rank x < rank y → responds x → responds y) := by
  have h := smallness_can_coexist_with_immediate_walking_in_some_animals_while_a_higher_rank_does_not_preserve_that_timetable Creature lamb child small responds rank young avoids higher stillDeveloping
  exact ⟨⟨avoids,stillDeveloping⟩,h.2⟩

/-- ST I. 101.2, s. c. What development excludes. -/
theorem a_strict_increase_in_the_exercise_of_a_power_precludes_its_having_already_attained_the_same_measure_at_birth
    (first mature : Nat)
    (someUse : 0 < first)
    (growth : first < mature)
    : 0 < first ∧ first ≠ mature ∧ ¬ (mature ≤ first) := by omega

/-- ST I. 101.2, co. The dependence on internal sense. -/
theorem an_organic_obstacle_to_the_operation_of_inner_sense_can_prevent_adult_rational_performance_while_leaving_age_appropriate_activity
    (Stage : Type)
    (early : Stage)
    (organReady innerReady full activity : Stage → Prop)
    (developing : ¬ organReady early)
    (need : ∀ s, innerReady s → organReady s)
    (depends : ∀ s, full s → innerReady s)
    (measure : activity early)
    : (activity early ∧ ¬ full early) ∧ ¬ (∀ s, activity s → full s) := by
  have limit := fun h => developing (need _ h)
  have n := immature_sensory_operations_limit_the_exercise_of_reason Stage early innerReady full limit depends
  exact ⟨⟨measure,n⟩,fun all => n (all _ measure)⟩

/-- ST I. 101.2, co. Two comparisons and their limits. -/
theorem the_suspension_of_sense_in_sleep_and_development_of_the_senses_in_childhood_block_full_judgment_by_distinct_conditions
    (Stage : Type)
    (sleep infant : Stage)
    (judges compares access mature : Stage → Prop)
    (standard : ∀ s, judges s → compares s)
    (reality : ∀ s, compares s → access s)
    (asleep : ¬ access sleep)
    (awake : access infant)
    (development : ¬ mature infant)
    (dependence : ∀ s, judges s → mature s)
    : (¬ judges sleep ∧ ¬ judges infant) ∧ sleep ≠ infant ∧ ¬ (∀ s, ¬ judges s → ¬ access s) := by
  have n := suspension_of_sense_limits_complete_judgment Stage sleep judges compares access standard reality asleep
  have i := fun h => development (dependence _ h)
  exact ⟨⟨n,i⟩,fun e => asleep (e ▸ awake),fun all => all _ i awake⟩

/-- ST I. 101.2, ad 1 Which deprivation is added by corruption. -/
theorem a_burden_of_corruption_can_restrict_an_operation_already_due_at_ones_age_while_immaturity_concerns_an_operation_not_yet_due
    (Act : Type)
    (present later : Act)
    (due intact impaired : Act → Prop)
    (age : due present ∧ ¬ due later)
    (sound : ∀ a, due a → intact a)
    (growth : ¬ intact later)
    (injury : ¬ impaired present)
    : (intact present ∧ ¬ impaired present) ∧ (¬ due later ∧ ¬ intact later) ∧ present ≠ later := by
  exact ⟨⟨sound _ age.1,injury⟩,⟨age.2,growth⟩,fun e => age.2 (e ▸ age.1)⟩

/-- ST I. 101.2, ad 2 What the fledgling adds to the comparison. -/
theorem a_single_early_response_in_one_animal_is_compatible_with_other_animals_developing_a_further_skill_under_instruction
    (Creature Skill : Type)
    (lamb bird : Creature)
    (avoidWolf fly : Skill)
    (early later : Creature → Skill → Prop)
    (response : early lamb avoidWolf)
    (fledgling : ¬ early bird fly ∧ later bird fly)
    : (early lamb avoidWolf ∧ later bird fly) ∧ ¬ (∀ x a, later x a → early x a) := by
  exact ⟨⟨response,fledgling.2⟩,fun all => fledgling.1 (all _ _ fledgling.2)⟩

end Aquinas.Prima
