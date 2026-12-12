import Scholasticism.Aquinas.BoundsOfFormAndBeing

namespace Aquinas.Prima

/-- ST I. 7.3, arg. 1 What the geometer supposes. -/
theorem treating_the_geometric_assumption_as_a_witness_transfers_the_line_from_the_proof_to_existence
    (Kind : Type)
    (assumed completeMagnitude : Kind → Prop)
    (construction : ∃ line, assumed line)
    (existentialReading : ∀ k, assumed k → completeMagnitude k)
    : ∃ k, completeMagnitude k := by obtain ⟨k,h⟩ := construction; exact ⟨k,existentialReading k h⟩

/-- ST I. 7.3, arg. 2 From a generic concept to a possible magnitude. -/
theorem a_generic_permission_yields_an_instance_only_if_some_species_admits_it
    (Kind : Type)
    (genusAllows : Prop)
    (admits actual : Kind → Prop)
    (compatible : genusAllows)
    (specialization : genusAllows → (∃ k, admits k))
    (instantiation : ∀ k, admits k → actual k)
    : ∃ k, actual k := by obtain ⟨k,h⟩ := specialization compatible; exact ⟨k,instantiation k h⟩

/-- ST I. 7.3, arg. 3 Division and addition as opposites. -/
theorem an_unbounded_sequence_of_divisions_gives_unbounded_addition_only_under_the_transfer_between_opposites
    (division addition : Nat → Prop)
    (continuum : ∀ n, division n)
    (opposites : ∀ n, division n → addition n)
    : ∀ n, addition (n + 1) := fun n => opposites _ (continuum _)

/-- ST I. 7.3, arg. 4 The temporal argument from a circular motion. -/
theorem unlimited_duration_of_motion_implies_an_unlimited_path_only_with_a_bound_on_time_from_path_size
    (bound : Nat)
    (attained : Nat → Prop)
    (continuation : ∀ n, attained n)
    : ∃ n, attained n ∧ bound < n := ⟨bound+1,continuation _,Nat.lt_succ_self _⟩

/-- ST I. 7.3, s. c. The surface as a limit. -/
theorem a_bounding_surface_excludes_an_unbounded_body_under_the_historical_definition
    (Kind : Type)
    (body bounded : Kind → Prop)
    (frontier : Kind → Kind → Prop)
    (surface : ∀ k, body k → (∃ s, frontier s k))
    (bounds : ∀ s k, frontier s k → bounded k)
    : ∀ k, body k → bounded k := by intro k h; obtain ⟨s,hs⟩ := surface _ h; exact bounds _ _ hs

/-- ST I. 7.3, co. A separate argument from natural motion. -/
theorem an_infinite_natural_body_with_neither_kind_of_natural_motion_contradicts_the_stated_physics
    (natural unbounded rectilinear circular : Prop)
    (motion : natural → rectilinear ∨ circular)
    (occupiesEverywhere : unbounded → ¬ rectilinear)
    (radii : unbounded → ¬ circular)
    : ¬ (natural ∧ unbounded) := fun ⟨body,h⟩ => (motion body).elim (occupiesEverywhere h) (radii h)

/-- ST I. 7.3, ad 1 How long the geometer’s line must be. -/
theorem a_sufficiently_long_finite_segment_for_each_construction_does_not_give_one_segment_for_every_construction

    : (∀ n : Nat, ∃ length : Nat, n < length) ∧ ¬ (∃ length : Nat, ∀ n : Nat, n ≤ length) := ⟨fun n => ⟨n+1,Nat.lt_succ_self _⟩,fun ⟨k,h⟩ => (Nat.not_succ_le_self k) (h (k+1))⟩

/-- ST I. 7.3, ad 2 The condition on each determinate species. -/
theorem universal_species_restrictions_cover_every_instance_of_a_genus
    (Kind : Type)
    (magnitude infinite : Kind → Prop)
    (species : Kind → Kind → Prop)
    (specified : ∀ k, magnitude k → (∃ s, species k s))
    (constraint : ∀ k s, species k s → ¬ infinite k)
    : ¬ (∃ k, magnitude k ∧ infinite k) := by rintro ⟨k,hm,hi⟩; obtain ⟨s,hs⟩ := specified k hm; exact constraint _ _ hs hi

/-- ST I. 7.3, ad 3 Part and whole as different measures. -/
theorem arbitrarily_many_parts_of_one_quantity_do_not_require_ever_larger_wholes
    (whole : Nat)
    (length : Nat → Nat)
    (conserved : ∀ stage, length stage = whole)
    : ∀ stage, length (stage + 1) = length stage ∧ stage < stage + 1 := fun n => ⟨(conserved _).trans (conserved _).symm,Nat.lt_succ_self _⟩

/-- ST I. 7.3, ad 4 Successive time and a simultaneously actual whole. -/
theorem successive_realization_of_every_phase_does_not_supply_a_time_when_all_phases_are_present

    : (∀ n : Nat, ∃ t : Nat, n = t) ∧ ¬ (∃ t : Nat, ∀ n : Nat, n = t) := ⟨fun n => ⟨n,rfl⟩,fun ⟨t,h⟩ => Nat.succ_ne_self t (h (t+1))⟩

/-- ST I. 7.4, arg. 1 The objector’s change of quantifiers. -/
theorem realizing_every_finite_stage_does_not_furnish_a_stage_beyond_all_natural_numbers

    : (∀ n : Nat, ∃ stage : Nat, n ≤ stage) ∧ ¬ (∃ stage : Nat, ∀ n : Nat, n ≤ stage) := ⟨fun n => ⟨n,Nat.le_refl _⟩,fun ⟨k,h⟩ => Nat.not_succ_le_self k (h (k+1))⟩

/-- ST I. 7.4, arg. 2 Possible instances of every species. -/
theorem the_availability_of_each_polygon_in_a_possible_construction_differs_from_all_polygons_in_one_construction

    : (∀ n : Nat, ∃ k : Nat, n ≤ k) ∧ ¬ (∃ k : Nat, ∀ n : Nat, n ≤ k) := realizing_every_finite_stage_does_not_furnish_a_stage_beyond_all_natural_numbers

/-- ST I. 7.4, arg. 3 Further objects compatible with a given collection. -/
theorem every_specific_finite_extension_may_be_compatible_although_no_finite_stage_contains_all_extensions

    : ∀ n : Nat, ∃ m : Nat, n < m ∧ n ≤ m := fun n => ⟨n+1,Nat.lt_succ_self _,Nat.le_succ _⟩

/-- ST I. 7.4, s. c. Wisdom on number, weight and measure. -/
theorem the_wisdom_text_excludes_an_unnumbered_created_collection_under_the_stated_reading
    (Kind : Type)
    (created : Kind → Prop)
    (counts : Kind → Nat → Prop)
    (assigned : Kind → Nat)
    (ordering : ∀ k, created k → counts k (assigned k))
    : ∀ k, created k → (∃ n, counts k n) := fun k h => ⟨assigned k,ordering _ h⟩

/-- ST I. 7.4, co. The smith’s hand, art and hammers. -/
theorem a_smith_requires_concurrent_instruments_without_requiring_every_replacement_hammer
    (Kind : Type)
    (first spare : Kind)
    (hammer available : Kind → Prop)
    (inUse : hammer first ∧ available first)
    (replacement : hammer spare ∧ ¬ available spare)
    : (∃ k, hammer k ∧ available k) ∧ ¬ (∀ k, hammer k → available k) := ⟨⟨first,inUse⟩,fun all => replacement.2 (all _ replacement.1)⟩

/-- ST I. 7.4, ad 1 The parts of a day. -/
theorem the_example_of_the_day_distinguishes_successive_existence_from_simultaneous_presence

    : (∀ n : Nat, ∃ t : Nat, n = t) ∧ ¬ (∃ t : Nat, ∀ n : Nat, n = t) := successive_realization_of_every_phase_does_not_supply_a_time_when_all_phases_are_present

/-- ST I. 7.4, ad 2 Three sides, four sides and the next species. -/
theorem the_number_of_sides_transfers_successive_growth_to_polygon_species

    : ∀ bound : Nat, ∃ index : Nat, bound < index + 3 := fun bound => ⟨bound,by omega⟩

/-- ST I. 7.4, ad 3 What every determinate multitude excludes. -/
theorem compatibility_of_a_successor_with_each_finite_count_does_not_remove_the_bound_of_any_one_species
    (Kind : Type)
    (current : Kind)
    (count : Kind → Nat)
    : ∃ n, count current < n := ⟨count current + 1,Nat.lt_succ_self _⟩

end Aquinas.Prima
