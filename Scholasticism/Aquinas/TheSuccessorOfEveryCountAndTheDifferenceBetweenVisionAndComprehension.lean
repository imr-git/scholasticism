import Scholasticism.Aquinas.SocratesIsHumanAndTheParticularPremiseOfChoice

namespace Aquinas.Prima

/-- ST I. 86.2, arg. 1 The inference from what exceeds every infinite magnitude. -/
theorem knowing_what_exceeds_another_object_gives_knowledge_of_the_lesser_only_under_a_transfer_of_the_mode_of_knowing
    (Object : Type)
    (god multitude : Object)
    (higher : Object → Object → Prop)
    (available : Object → Prop)
    (excellence : higher god multitude)
    (access : available god)
    (absentCount : ¬ available multitude)
    : ((∀ x y, higher x y → available x → available y) → available multitude) ∧ ¬ (∀ x y, higher x y → available x → available y) := by
  have route : (∀ x y, higher x y → available x → available y) → available multitude := fun all => all _ _ excellence access
  exact ⟨route,fun all => absentCount (route all)⟩

/-- ST I. 86.2, arg. 2 The species of number, proportion and figure. -/
theorem the_number_of_sides_of_a_polygon_has_no_largest_admissible_value
    (n : Nat)
    (polygon : 3 ≤ n)
    : 3 ≤ n + 1 ∧ n < n + 1 ∧ ¬ (∀ k, 3 ≤ k → k ≤ n) := by
  refine ⟨by omega,by omega,?_⟩
  intro all
  have h := all (n+1) (by omega)
  omega

/-- ST I. 86.2, arg. 3 What pairwise coexistence permits. -/
theorem any_pair_of_items_can_be_present_at_one_finite_stage_without_a_single_stage_containing_them_all

    : (∀ i j : Nat, ∃ n, i ≤ n ∧ j ≤ n) ∧ ¬ (∃ n : Nat, ∀ i, i ≤ n) := by
  constructor
  · intro i j
    exact ⟨i+j,by omega,by omega⟩
  · rintro ⟨n,h⟩
    have hnext := h (n+1)
    omega

/-- ST I. 86.2, arg. 4 Power extending to further objects. -/
theorem an_unbounded_range_of_possible_later_considerations_does_not_require_an_infinite_completed_stock
    (stage : Nat)
    : (∀ n : Nat, ∃ k, n ≤ k) ∧ (∃ n, stage < n) ∧ ¬ (∀ n, n ≤ stage) := by
  exact ⟨fun n => ⟨n,Nat.le_refl n⟩,⟨stage+1,by omega⟩,fun h => by have z := h (stage+1); omega⟩

/-- ST I. 86.2, s. c. The sense in which infinity is unknown. -/
theorem when_a_quantitative_account_requires_a_bound_no_bounded_account_exhausts_an_unbounded_multitude
    (Survey : Type)
    (limitOf : Survey → Nat)
    (recorded : Survey → Nat → Prop)
    (finiteSurvey : ∀ s n, recorded s n → n ≤ limitOf s)
    : ∀ s, ∃ n, ¬ recorded s n := by
  intro s
  refine ⟨limitOf s + 1,?_⟩
  intro h
  have bound := finiteSurvey _ _ h
  omega

/-- ST I. 86.2, co. A further term after every enumeration. -/
theorem each_finite_step_in_a_distinct_enumeration_leaves_a_further_step_while_the_extension_rule_holds_at_every_step
    (exhausts : Nat → Prop)
    (completion : ∀ n, exhausts n → (∀ m, ¬ n < m))
    : (∀ n : Nat, ∃ m, n < m) ∧ ¬ (∃ n, exhausts n) := by
  have more : ∀ n : Nat, ∃ m, n < m := fun n => ⟨n+1,by omega⟩
  exact ⟨more,potentially_unbounded_enumeration_has_no_last_stage Nat (fun m n => n < m) exhausts more completion⟩

/-- ST I. 86.2, co. From acts to retained knowledge. -/
theorem distinct_habits_acquired_only_from_prior_considerations_cannot_include_a_term_beyond_every_item_so_far_considered
    (attended retained : Nat → Nat → Prop)
    (finitePast : ∀ t k, attended t k → k ≤ t)
    (acquired : ∀ n k, retained n k → (∃ t, t ≤ n ∧ attended t k))
    : (∀ n, ¬ retained n (n+1)) ∧ ¬ (∃ n, ∀ k, retained n k) := by
  have nextCase : ∀ n, ¬ retained n (n+1) := by
    intro n h
    obtain ⟨t,ht,seen⟩ := acquired _ _ h
    have bound := finitePast _ _ seen
    omega
  exact ⟨nextCase,fun ⟨n,h⟩ => nextCase n (h _)⟩

/-- ST I. 86.2, ad 1 Formal infinity and the measure of a viewer. -/
theorem a_created_viewer_can_see_god_by_glory_while_still_lacking_comprehension
    (Viewer : Type)
    (blessed : Viewer)
    (created sees comprehends unlimited : Viewer → Prop)
    (gift : created blessed ∧ sees blessed)
    (finiteLight : ∀ x, created x → ¬ unlimited x)
    (adequate : ∀ x, comprehends x → unlimited x)
    : (sees blessed ∧ ¬ comprehends blessed) ∧ ¬ (∀ x, sees x → comprehends x) := by
  have bound := vision_falls_short_of_comprehension Viewer created comprehends unlimited finiteLight adequate blessed gift.1
  exact ⟨⟨gift.2,bound⟩,fun all => bound (all _ gift.2)⟩

/-- ST I. 86.2, ad 2 A figure known only in its genus. -/
theorem a_general_principle_can_cover_a_polygon_beyond_the_last_shape_the_learner_has_imagined
    (limitCount : Nat)
    (imagined distinctKnowledge : Nat → Prop)
    (startCount : 3 ≤ limitCount)
    (bound : ∀ n, imagined n → n ≤ limitCount)
    (acquisition : ∀ n, distinctKnowledge n → imagined n)
    : 3 ≤ limitCount + 1 ∧ ¬ distinctKnowledge (limitCount + 1) ∧ ¬ (∀ n, 3 ≤ n → distinctKnowledge n) := by
  have valid : 3 ≤ limitCount+1 := by omega
  have miss : ¬ distinctKnowledge (limitCount+1) := fun h => by have z := bound _ (acquisition _ h); omega
  exact ⟨valid,miss,fun all => miss (all _ valid)⟩

/-- ST I. 86.2, ad 3 Entry and coexistence. -/
theorem simultaneous_retention_is_consistent_with_successive_entry_and_a_finite_acquisition_boundary
    (first second current : Nat)
    (orderLaw : first < second)
    (present : second ≤ current)
    : (first ≤ current ∧ second ≤ current ∧ first ≠ second) ∧ ¬ current + 1 ≤ current := by omega

/-- ST I. 86.2, ad 4 The extension of a universal. -/
theorem a_single_abstract_predicate_can_apply_beyond_every_bound_on_the_individuals_already_encountered
    (covered : Nat → Prop)
    (metAt : Nat → Nat → Prop)
    (universal : ∀ k, covered k)
    (finiteHistory : ∀ n k, metAt n k → k ≤ n)
    : ∀ n, ∃ k, covered k ∧ ¬ metAt n k := by
  intro n
  refine ⟨n+1,universal _,?_⟩
  intro h
  have bound := finiteHistory _ _ h
  omega

end Aquinas.Prima
