import Scholasticism.Aquinas.BirthBaptismAndTheBeginningOfAPersonalCharge

namespace Aquinas.Prima

/-- ST I. 113.6, arg. 1 Babylon and the vineyard. -/
theorem the_unhealed_city_and_the_exposed_vineyard_show_different_failures_of_protection_without_measuring_its_whole_extent
    (Charge Effect : Type)
    (city vineyard : Charge)
    (cure hedge other : Effect)
    (achieved : Charge → Effect → Prop)
    (illness : ¬ achieved city cure)
    (exposure : ¬ achieved vineyard hedge)
    (retained : achieved city other ∧ achieved vineyard other)
    : (cure ≠ other ∧ hedge ≠ other) ∧ ¬ (∀ c e, ¬ achieved c e → (∀ f, ¬ achieved c f)) := by
  exact ⟨⟨fun eq => illness (eq ▸ retained.1),fun eq => exposure (eq ▸ retained.2)⟩,fun rule => rule _ _ illness _ retained.1⟩

/-- ST I. 113.6, arg. 2 The lament on the cross. -/
theorem divine_permission_of_the_sufferers_trial_yields_no_argument_from_rank_alone_to_total_angelic_abandonment
    (Agent Effect : Type)
    (principal minister : Agent)
    (trial other : Effect)
    (prevents : Agent → Effect → Prop)
    (permission : ¬ prevents principal trial)
    (follows : ∀ e, ¬ prevents principal e → ¬ prevents minister e)
    (care : prevents minister other)
    : (¬ prevents minister trial ∧ prevents minister other) ∧ trial ≠ other := by
  have n := follows _ permission
  exact ⟨⟨n,care⟩,fun eq => n (eq ▸ care)⟩

/-- ST I. 113.6, arg. 3 The place at which the guard is present. -/
theorem successive_presence_in_heaven_and_at_the_ward_establishes_a_local_absence_only
    (Stage : Type)
    (heavenly earthly : Stage)
    (inHeaven here effective : Stage → Prop)
    (locations : inHeaven heavenly ∧ here earthly)
    (finite : ∀ t, inHeaven t → ¬ here t)
    (service : effective heavenly)
    : (¬ here heavenly ∧ heavenly ≠ earthly) ∧ ¬ (∀ t, effective t → here t) := by
  have n := finite _ locations.1
  exact ⟨⟨n,fun e => n (e ▸ locations.2)⟩,fun law => n (law _ service)⟩

/-- ST I. 113.6, s. c. The prowling adversary. -/
theorem the_continuing_activity_of_the_adversary_supports_constant_defense_only_with_a_comparison_of_the_reach_of_the_two_offices
    (Stage : Type)
    (onWay searched defended : Stage → Prop)
    (adversary : ∀ t, onWay t → searched t)
    (strongerCare : ∀ t, onWay t → searched t → defended t)
    : (∀ t, onWay t → defended t) ∧ ¬ (∃ t, onWay t ∧ ¬ defended t) := by
  have all := fun t h => strongerCare t h (adversary t h)
  exact ⟨all,fun ⟨t,h,n⟩ => n (all t h)⟩

/-- ST I. 113.6, co. Being and the extent of protection. -/
theorem the_universal_scope_of_providence_includes_the_ward_during_a_trial_that_the_guardian_is_permitted_to_leave_unprevented
    (Person Effect : Type)
    (ward : Person)
    (ordeal : Effect)
    (existsNow underProvidence guarded : Person → Prop)
    (permitted blocks : Person → Effect → Prop)
    (being : existsNow ward)
    (universalCare : ∀ p, existsNow p → underProvidence p)
    (execution : ∀ p, underProvidence p → guarded p)
    (leave : permitted ward ordeal)
    (order : ∀ p e, permitted p e → ¬ blocks p e)
    : (underProvidence ward ∧ guarded ward ∧ ¬ blocks ward ordeal) ∧ ¬ (∀ p, guarded p → (∀ e, blocks p e)) := by
  have p := universalCare _ being
  have h := permitting_one_tribulation_is_compatible_with_continuing_guardianship Person Effect ward ordeal underProvidence guarded permitted blocks p execution leave order
  exact ⟨⟨p,h⟩,fun law => h.2 (law _ h.1 _)⟩

/-- ST I. 113.6, ad 1 The answer shared by the first two objections. -/
theorem a_city_left_to_tribulation_and_a_sufferer_left_to_pain_can_both_remain_within_the_providence_that_permits_each_event
    (Person Effect : Type)
    (city sufferer : Person)
    (siege pain : Effect)
    (guarded : Person → Prop)
    (permits : Person → Effect → Prop)
    (twoCases : permits city siege ∧ permits sufferer pain)
    (retained : guarded city ∧ guarded sufferer)
    : (guarded city ∧ permits city siege) ∧ (guarded sufferer ∧ permits sufferer pain) ∧ ¬ (∀ p e, permits p e → ¬ guarded p) := by
  exact ⟨⟨retained.1,twoCases.1⟩,⟨retained.2,twoCases.2⟩,fun law => law _ _ twoCases.1 retained.1⟩

/-- ST I. 113.6, ad 3 Availability of the guardian. -/
theorem locally_leaving_the_ward_preserves_effective_care_when_the_guardian_can_know_the_need_and_reach_it_without_delay
    (Stage : Type)
    (away : Stage)
    (present knows canAttend available : Stage → Prop)
    (location : ¬ present away)
    (information : knows away)
    (immediacy : canAttend away)
    (duty : ∀ t, knows t → canAttend t → available t)
    : (¬ present away ∧ available away) ∧ ¬ (∀ t, available t → present t) := by
  have a := duty _ information immediacy
  exact ⟨⟨location,a⟩,fun rule => location (rule _ a)⟩

end Aquinas.Prima
