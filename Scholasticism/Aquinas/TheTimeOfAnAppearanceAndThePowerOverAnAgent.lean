import Scholasticism.Aquinas.BodilyDispositionJudgmentAndThePowerToRefuse

namespace Aquinas.Prima

/-- ST I. 115.5, arg. 1 The timing attributed to the moon. -/
theorem a_pattern_in_the_time_of_an_attack_cannot_discriminate_between_external_compulsion_and_an_agents_choice_of_time
    (Episode : Type)
    (selected : Episode)
    (atPhase chosen compelled : Episode → Prop)
    (timing : atPhase selected ∧ chosen selected)
    (agency : ∀ e, chosen e → ¬ compelled e)
    : (atPhase selected ∧ ¬ compelled selected) ∧ ¬ (∀ e, atPhase e → compelled e) := by
  have n := agency _ timing.2
  exact ⟨⟨timing.1,n⟩,fun rule => n (rule _ timing.1)⟩

/-- ST I. 115.5, arg. 2 The inference from the practitioner’s timing. -/
theorem attendance_at_selected_times_does_not_show_that_the_time_has_power_over_the_one_who_attends
    (Event : Type)
    (event : Event)
    (scheduled answered compelled : Event → Prop)
    (observation : scheduled event ∧ answered event)
    (freeResponse : ¬ compelled event)
    : (scheduled event ∧ answered event ∧ ¬ compelled event) ∧ ¬ (∀ x, scheduled x → answered x → compelled x) := by
  exact ⟨⟨observation.1,observation.2,freeResponse⟩,fun all => freeResponse (all _ observation.1 observation.2)⟩

/-- ST I. 115.5, arg. 3 An argument from a lower body. -/
theorem greater_physical_power_supports_the_argument_from_lesser_objects_only_if_the_reported_responses_are_physical_effects
    (Item : Type)
    (token star : Item)
    (strength : Item → Nat)
    (acknowledged compels : Item → Prop)
    (greater : strength token < strength star)
    (meaning : acknowledged token ∧ ¬ compels token)
    (scope : ¬ compels star)
    : (strength token < strength star ∧ acknowledged token ∧ ¬ compels star) ∧ ¬ (∀ x y, acknowledged x → strength x < strength y → compels y) := by
  exact ⟨⟨greater,meaning.1,scope⟩,fun all => scope (all _ _ meaning.1 greater)⟩

/-- ST I. 115.5, s. c. A principle about active and passive rank. -/
theorem a_strict_order_requiring_the_agent_to_be_higher_than_the_patient_excludes_physical_rule_in_the_reverse_direction
    (Being : Type)
    (intellect star : Being)
    (rank : Being → Nat)
    (actsOn : Being → Being → Prop)
    (hierarchy : rank star < rank intellect)
    (agency : ∀ x y, actsOn x y → rank y < rank x)
    : ¬ actsOn star intellect ∧ star ≠ intellect := by
  exact ⟨fun h => (Nat.lt_asymm hierarchy) (agency _ _ h),fun e => (Nat.ne_of_lt hierarchy) (congrArg rank e)⟩

/-- ST I. 115.5, co. The three reported accounts. -/
theorem the_accounts_of_reduction_to_stars_aerial_embodiment_and_separate_intellect_propose_different_routes_of_influence
    (Being : Type)
    (spirit imagined : Being)
    (bodily connected influenced : Being → Prop)
    (separate : ¬ bodily spirit ∧ ¬ connected spirit)
    (embodied : connected imagined)
    (routes : ∀ x, influenced x → bodily x ∨ connected x)
    : (¬ influenced spirit ∧ spirit ≠ imagined) ∧ ¬ (∀ x, influenced x) := by
  have n := a_disembodied_intellect_lacks_the_organic_route_of_celestial_influence Being spirit bodily connected influenced separate routes
  exact ⟨⟨n,fun e => separate.2 (e ▸ embodied)⟩,fun all => n (all _)⟩

/-- ST I. 115.5, ad 1 Blame and receptivity. -/
theorem selecting_a_time_to_cast_blame_on_the_moon_is_distinct_from_the_proposed_medical_susceptibility_of_the_patient
    (Agent : Type)
    (patient spirit : Agent)
    (susceptible choosesTime accusedMoon : Agent → Prop)
    (body : susceptible patient)
    (choice : choosesTime spirit ∧ accusedMoon spirit)
    (separate : ¬ susceptible spirit)
    : (susceptible patient ∧ choosesTime spirit ∧ patient ≠ spirit) ∧ ¬ (∀ a, accusedMoon a → susceptible a) := by
  exact ⟨⟨body,choice.1,fun e => separate (e ▸ body)⟩,fun all => separate (all _ choice.2)⟩

/-- ST I. 115.5, ad 2 Why choose that occasion?. -/
theorem a_reason_for_choosing_an_occasion_and_the_aptitude_of_material_at_that_occasion_can_coexist_without_compulsion_of_the_agent
    (Occasion : Type)
    (chosen : Occasion)
    (deceptive apt selected compelled : Occasion → Prop)
    (conditions : deceptive chosen ∧ apt chosen)
    (decision : ∀ t, deceptive t ∨ apt t → selected t)
    (free : ¬ compelled chosen)
    : (selected chosen ∧ deceptive chosen ∧ apt chosen) ∧ ¬ (∀ t, selected t → compelled t) := by
  have s := decision _ (Or.inr conditions.2)
  exact ⟨⟨s,conditions⟩,fun law => free (law _ s)⟩

/-- ST I. 115.5, ad 3 Augustine’s distinction of food and sign. -/
theorem the_sign_of_honor_can_be_wanted_under_its_meaning_without_being_food_for_a_body
    (Object : Type)
    (token food : Object)
    (desired honored nourishes : Object → Prop)
    (sign : honored token ∧ ¬ nourishes token)
    (appetite : desired food ∧ nourishes food)
    (intent : ∀ x, honored x → desired x)
    : (desired token ∧ desired food ∧ token ≠ food) ∧ ¬ (∀ x, desired x → nourishes x) := by
  have d := intent _ sign.1
  exact ⟨⟨d,appetite.1,fun e => sign.2 (e ▸ appetite.2)⟩,fun rule => sign.2 (rule _ d)⟩

end Aquinas.Prima
