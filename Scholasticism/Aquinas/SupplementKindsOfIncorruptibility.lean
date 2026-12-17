import Scholasticism.Aquinas.SupplementBrightnessOfTheElements

import Scholasticism.Aquinas.HumanSoul

namespace Aquinas.Supplement

/-- ST Suppl. 91.5, arg. 1 Organisms as ornaments of elements. -/
theorem the_continued_need_for_ornament_preserves_organisms_only_if_their_present_ornamental_role_persists
    (Kind : Type)
    (plant beast : Kind)
    (ornament survives : Kind → Prop)
    (role : ornament plant ∧ ornament beast)
    (finalOffice : ∀ k, ornament k → survives k)
    : survives plant ∧ survives beast := ⟨finalOffice _ role.1,finalOffice _ role.2⟩

/-- ST Suppl. 91.5, arg. 2 What follows from service?. -/
theorem the_comparison_of_service_includes_animals_plants_and_minerals_if_service_alone_suffices
    (Kind : Type)
    (beast plant mineral : Kind)
    (serves glorified : Kind → Prop)
    (offices : serves beast ∧ serves plant ∧ serves mineral)
    (sufficient : ∀ k, serves k → glorified k)
    : glorified beast ∧ glorified plant ∧ glorified mineral := ⟨sufficient _ offices.1,sufficient _ offices.2.1,sufficient _ offices.2.2⟩

/-- ST Suppl. 91.5, arg. 3 Perfections of the whole. -/
theorem a_perfect_universe_would_retain_every_present_species_if_its_requirements_were_invariant_across_states
    (Kind : Type)
    (plant : Kind)
    (nowRequired laterRequired presentLater : Kind → Prop)
    (presentRole : nowRequired plant)
    (invariance : ∀ k, nowRequired k → laterRequired k)
    (perfection : ∀ k, laterRequired k → presentLater k)
    : presentLater plant := perfection _ (invariance _ presentRole)

/-- ST Suppl. 91.5, arg. 4 Which comparison of nobility?. -/
theorem preservation_of_elements_reaches_higher_living_forms_only_if_survival_is_monotone_in_that_rank
    (Kind : Type)
    (element plant : Kind)
    (formRank : Kind → Nat)
    (survives : Kind → Prop)
    (former : survives element)
    (higher : formRank element < formRank plant)
    (monotone : ∀ x y, formRank x < formRank y → survives x → survives y)
    : survives plant := monotone _ _ higher former

/-- ST Suppl. 91.5, arg. 5 Species continuity as the object of appetite. -/
theorem an_unlimited_species_end_follows_only_with_an_unlimited_scope_for_natural_appetite
    (aims speciesExists : Nat → Prop)
    (unbounded : ∀ n, aims n)
    (fulfillment : ∀ n, aims n → speciesExists n)
    : ∀ n, speciesExists n := fun n => fulfillment _ (unbounded n)

/-- ST Suppl. 91.5, s. c. 1 All, some or none. -/
theorem an_impossible_individual_and_a_uniform_judgment_of_retention_exclude_partial_survival
    (Kind : Type)
    (gone : Kind)
    (retained sameForm : Kind → Prop)
    (loss : ¬ sameForm gone)
    (identity : retained gone → sameForm gone)
    (uniformity : ∀ x y, retained x → retained y)
    : ∀ x, ¬ retained x := fun x h => loss (identity (uniformity x gone h))

/-- ST Suppl. 91.5, s. c. 2 The condition for permanence of the species. -/
theorem a_species_assumed_to_depend_on_continual_generation_cannot_endure_after_the_motion_sustaining_generation_ceases
    (complete generation motion species : Prop)
    (goal : complete)
    (completion : complete → ¬ generation)
    (limitedOffice : motion → generation)
    (biology : species → motion)
    : ¬ species := fun h => the_end_of_generation_yields_cessation_of_its_cosmological_instrument_under_a_purpose_limited_rule _ _ _ goal completion limitedOffice (biology h)

/-- ST Suppl. 91.5, s. c. 3 The green plants and living creatures in Genesis 9. -/
theorem ending_the_need_for_nutrition_excludes_a_resource_only_if_it_has_no_remaining_purpose
    (Kind : Type)
    (plant beast : Kind)
    (remains hasOffice : Kind → Prop)
    (nutrition : Prop)
    (change : ¬ nutrition)
    (purpose : ∀ k, remains k → hasOffice k)
    (restriction : ∀ k, hasOffice k → nutrition)
    : ¬ remains plant ∧ ¬ remains beast := ⟨fun h => change (restriction _ (purpose _ h)),fun h => change (restriction _ (purpose _ h))⟩

/-- ST Suppl. 91.5, co. The classification used by the author. -/
theorem a_kind_corruptible_in_whole_parts_and_form_fails_all_three_routes_to_incorruption
    (Kind : Type)
    (mixed : Kind)
    (whole parts form renewed : Kind → Prop)
    (division : ∀ k, renewed k → whole k ∨ parts k ∨ form k)
    (loss : ¬ whole mixed ∧ ¬ parts mixed ∧ ¬ form mixed)
    : ¬ renewed mixed := fun h => (division _ h).elim loss.1 (fun alternatives => alternatives.elim loss.2.1 loss.2.2)

/-- ST Suppl. 91.5, co. Why the human case differs. -/
theorem the_persistence_of_the_rational_form_supplies_the_human_case_even_where_the_bodily_whole_dissolves
    (Kind : Type)
    (soul : Kind)
    (perSe perAccidens corruptible subsists pureForm losesForm : Kind → Prop)
    (humanQualified : Prop)
    (division : ∀ k, corruptible k → perSe k ∨ perAccidens k)
    (standing : subsists soul)
    (independence : ∀ k, subsists k → ¬ perAccidens k)
    (pure : pureForm soul)
    (separation : ∀ k, perSe k → losesForm k)
    (identity : ∀ k, pureForm k → ¬ losesForm k)
    (link : (¬ corruptible soul) → humanQualified)
    : humanQualified := link (Aquinas.Prima.two_modes_of_corruption_are_excluded_for_a_subsistent_form _ _ _ _ _ _ _ _ division standing independence pure separation identity)

/-- ST Suppl. 91.5, ad 1 Adornment by a determinate operation. -/
theorem an_ornament_defined_by_exercising_elemental_powers_has_no_such_office_when_the_corresponding_activity_ends
    (Kind : Type)
    (organism : Kind)
    (adorns exercises : Kind → Prop)
    (activeOrder : Prop)
    (specialization : ∀ k, adorns k → exercises k)
    (condition : ∀ k, exercises k → activeOrder)
    (finalState : ¬ activeOrder)
    : ¬ adorns organism := fun h => finalState (condition _ (specialization _ h))

/-- ST Suppl. 91.5, ad 2 The qualifications of merit and of its recipient. -/
theorem merit_on_anothers_behalf_cannot_supply_an_incapacity_in_the_recipient
    (Kind : Type)
    (animal : Kind)
    (free ownMerit capable meritedFor : Kind → Prop)
    (nature : ¬ free animal ∧ ¬ capable animal)
    (agency : ∀ k, ownMerit k → free k)
    (reception : ∀ k, meritedFor k → capable k)
    : ¬ ownMerit animal ∧ ¬ meritedFor animal := ⟨fun h => nature.1 (agency _ h),fun h => nature.2 (reception _ h)⟩

/-- ST Suppl. 91.5, ad 3 Mutable perfection and final perfection. -/
theorem being_required_by_one_state_of_perfection_need_not_be_required_by_every_state
    (Kind : Type)
    (plant : Kind)
    (presentRequired finalRequired fitted : Kind → Prop)
    (presentRole : presentRequired plant)
    (naturalKind : ¬ fitted plant)
    (condition : ∀ k, finalRequired k → fitted k)
    : ¬ (∀ k, presentRequired k → finalRequired k) := fun h => naturalKind (condition _ (h _ presentRole))

/-- ST Suppl. 91.5, ad 4 Two axes of comparison. -/
theorem ordering_by_incorruption_may_reverse_an_order_by_the_perfection_of_the_living_form
    (Kind : Type)
    (plant element : Kind)
    (life persistence : Kind → Nat)
    (lifeRank : life element < life plant)
    (durationRank : persistence plant < persistence element)
    : ¬ (∀ x y, life x < life y → persistence x < persistence y) := fun h => (Nat.lt_asymm durationRank) (h _ _ lifeRank)

/-- ST Suppl. 91.5, ad 5 The duration of a natural appetite. -/
theorem an_appetite_scoped_to_the_duration_of_its_cause_can_be_fulfilled_even_when_the_species_ceases_afterward
    (endTime : Nat)
    (acts aims species : Nat → Prop)
    (scope : ∀ n, aims n → acts n)
    (sustains : ∀ n, acts n → species n)
    (endState : ¬ species endTime)
    : (∀ n, aims n → species n) ∧ ¬ aims endTime := ⟨fun n h => sustains _ (scope _ h),fun h => endState (sustains _ (scope _ h))⟩

end Aquinas.Supplement
