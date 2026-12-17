import Scholasticism.Aquinas.TheTwoCommandsInTheGardenAndTheMealOfTheRisenChrist

namespace Aquinas.Prima

/-- ST I. 97.4, arg. 1 The reach of a corruptible cause. -/
theorem a_food_that_is_itself_consumed_can_prevent_dissolution_for_a_time_without_conferring_an_inexhaustible_power
    (duration : Nat)
    (actsAt : Nat → Prop)
    (positive : 0 < duration)
    (limit : ∀ n, actsAt n ↔ n < duration)
    : actsAt 0 ∧ ¬ actsAt duration ∧ ¬ (∀ n, actsAt n) := by
  have n := fun h => (Nat.lt_irrefl duration) ((limit _).1 h)
  exact ⟨(limit _).2 positive,n,fun all => n (all _)⟩

/-- ST I. 97.4, arg. 2 One remedy among several conditions. -/
theorem natural_replenishment_or_strengthening_need_not_make_up_the_whole_cause_of_enduring_life
    (Course : Type)
    (garden : Course)
    (eats strengthened confirmed : Course → Prop)
    (food : eats garden)
    (strength : ∀ c, eats c → strengthened c)
    (incomplete : ¬ confirmed garden)
    : (strengthened garden ∧ ¬ confirmed garden) ∧ ¬ (∀ c, strengthened c → confirmed c) := by
  have s := strength _ food
  exact ⟨⟨s,incomplete⟩,fun all => incomplete (all _ s)⟩

/-- ST I. 97.4, arg. 3 Nectar or ambrosia. -/
theorem neither_of_aristotles_two_purposes_of_ambrosia_proves_that_eating_causes_intrinsic_eternity
    (Meal : Type)
    (nectar : Meal)
    (pleasureOnly sustains explains independent : Meal → Prop)
    (division : pleasureOnly nectar ∨ sustains nectar)
    (enjoyment : ∀ m, pleasureOnly m → ¬ explains m)
    (need : ∀ m, sustains m → ¬ independent m)
    : ¬ (explains nectar ∧ independent nectar) := by
  intro h
  exact division.elim (fun p => enjoyment _ p h.1) (fun q => need _ q h.2)

/-- ST I. 97.4, s. c. 1 The guarded access in Genesis 3. -/
theorem the_exclusion_from_the_tree_in_genesis_supplies_a_means_end_connection_without_implying_irrevocability_after_one_meal
    (Course : Type)
    (barred permitted : Course)
    (access eats continued : Course → Prop)
    (gates : ¬ access barred ∧ access permitted)
    (meal : eats permitted)
    (provision : ∀ c, eats c → continued c)
    (necessary : ∀ c, eats c → access c)
    : (¬ eats barred ∧ eats permitted ∧ continued permitted) ∧ barred ≠ permitted := by
  exact ⟨⟨fun e => gates.1 (necessary _ e),meal,provision _ meal⟩,fun e => gates.1 (e ▸ gates.2)⟩

/-- ST I. 97.4, s. c. 2 The counterfactual in Question XIX. -/
theorem ambrosiasters_counterfactual_access_after_the_fall_does_not_assert_that_the_expelled_adam_ate
    (Course : Type)
    (expelled allowed : Course)
    (fallen eats preserved : Course → Prop)
    (cases : fallen expelled ∧ fallen allowed)
    (access : ¬ eats expelled ∧ eats allowed)
    (fruit : ∀ c, eats c → preserved c)
    : (fallen allowed ∧ preserved allowed) ∧ (fallen expelled ∧ ¬ eats expelled) ∧ allowed ≠ expelled := by
  exact ⟨⟨cases.2,fruit _ access.2⟩,⟨cases.1,access.1⟩,fun e => access.1 (e ▸ access.2)⟩

/-- ST I. 97.4, co. Growth, maintenance and decline. -/
theorem replacing_what_is_lost_and_restoring_the_power_to_assimilate_are_two_different_remedies
    (loss young mature aged : Nat)
    (stages : loss < young ∧ mature = loss ∧ aged < loss)
    : (0 < young - loss ∧ mature - loss = 0) ∧ (0 < loss - aged ∧ aged < young) ∧ young ≠ mature := by omega

/-- ST I. 97.4, co. Wine and added water. -/
theorem a_fixed_quantity_of_wine_in_successively_larger_mixtures_gives_a_decreasing_share_at_each_addition_of_water
    (water added : Nat)
    (more : 0 < added)
    : 1 * (1 + water) < 1 * (1 + water + added) ∧ 1 + water ≠ 1 + water + added := by omega

/-- ST I. 97.4, co. The finite duration of one eating. -/
theorem when_one_finite_eating_has_expired_continuing_animal_life_requires_renewal_if_translation_has_not_occurred
    (Interval : Type)
    (first second : Interval)
    (expires persists renewed translated : Interval → Prop)
    (intervals : first ≠ second)
    (ends : expires first ∧ expires second)
    (living : persists first ∧ persists second)
    (alternatives : ∀ t, expires t → persists t → renewed t ∨ translated t)
    (ordinary : ¬ translated first ∧ ¬ translated second)
    : (renewed first ∧ renewed second) ∧ (∃ x y, x ≠ y ∧ renewed x ∧ renewed y) := by
  have a := finite_preservation_by_the_tree_calls_for_renewal_or_translation Interval first expires persists renewed translated ends.1 living.1 alternatives ordinary.1
  have b := finite_preservation_by_the_tree_calls_for_renewal_or_translation Interval second expires persists renewed translated ends.2 living.2 alternatives ordinary.2
  exact ⟨⟨a,b⟩,⟨first,second,intervals,a,b⟩⟩

/-- ST I. 97.4, co. The last eating in Bede’s account. -/
theorem bedes_commanded_final_eating_supplies_a_transition_that_an_ordinary_renewal_does_not_supply_in_the_summa
    (Stage : Type)
    (initial completed : Stage)
    (nourished maintained canDie confirmed needsFood commanded : Stage → Prop)
    (ordinary : nourished initial)
    (food : ∀ t, nourished t → maintained t)
    (exposure : canDie initial)
    (finality : ∀ t, confirmed t → ¬ canDie t)
    (need : needsFood initial)
    (command : commanded completed)
    (result : ∀ t, commanded t → confirmed t)
    (glorified : ∀ t, confirmed t → ¬ needsFood t)
    : (maintained initial ∧ ¬ confirmed initial) ∧ (confirmed completed ∧ ¬ needsFood completed) ∧ initial ≠ completed := by
  have h := Lombard.the_commanded_final_eating_in_bedes_account_marks_a_transition_which_ordinary_food_does_not_produce initial completed nourished maintained canDie confirmed needsFood commanded ordinary food exposure finality need command result glorified
  exact ⟨⟨h.1.1,h.1.2.2⟩,⟨h.2.1.1,h.2.1.2.1⟩,fun e => h.1.2.2 (e ▸ h.2.1.1)⟩

/-- ST I. 97.4, ad 1 The answer to both sets of arguments. -/
theorem the_objections_and_the_two_contraries_converge_when_absolute_incorruptibility_is_distinguished_from_a_finite_barrier_to_corruption
    (Course : Type)
    (first : Course)
    (ate repeated finalCondition finiteAid : Course → Prop)
    (eating : ate first)
    (once : ¬ repeated first)
    (hypothesis : ∀ c, finalCondition c → repeated c)
    (remedy : ∀ c, ate c → finiteAid c)
    : (ate first ∧ finiteAid first ∧ ¬ finalCondition first) ∧ ¬ (∀ c, ate c → finalCondition c) := by
  have h := Lombard.one_eating_of_the_tree_need_not_confer_the_effect_assigned_to_repeated_eating first ate repeated finalCondition eating once hypothesis
  exact ⟨⟨h.1,remedy _ eating,fun c => once (hypothesis _ c)⟩,h.2⟩

end Aquinas.Prima
