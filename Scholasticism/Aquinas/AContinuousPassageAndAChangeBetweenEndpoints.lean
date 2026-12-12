import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.NormNum
import Scholasticism.Aquinas.SupplementTimeOfMotion
import Scholasticism.Aquinas.TheMovingBodyAndTheSuccessiveApplicationOfPower

namespace Aquinas.Prima

/-- ST I. 53.2, arg. 1 The counting argument made precise. -/
theorem a_finite_list_of_contacts_cannot_include_every_point_strictly_inside_a_nonempty_real_interval
    (start finish : Real)
    (contacts : Finset Real)
    (length : start < finish)
    : ∃ x, start < x ∧ x < finish ∧ x ∉ contacts := by
  obtain ⟨x,h,no⟩ := (Set.Ioo_infinite length).exists_not_mem_finset contacts
  exact ⟨x,h.1,h.2,no⟩

/-- ST I. 53.2, arg. 2 Three named places and two thoughts. -/
theorem thinking_of_gaul_and_then_syria_without_italy_supplies_a_sequence_of_objects_which_need_not_be_a_journey_of_the_thinker
    (Kind : Type)
    (gaul italy syria : Kind)
    (thought : Bool → Kind)
    (first : thought false = gaul)
    (second : thought true = syria)
    (geography : italy ≠ gaul ∧ italy ≠ syria)
    : (∃ t, thought t = gaul) ∧ (∃ t, thought t = syria) ∧ ¬ (∃ t, thought t = italy) := by
  exact a_discontinuous_change_can_omit_an_intermediate_place Kind gaul italy syria thought first second geography

/-- ST I. 53.2, s. c. The argument on the other side. -/
theorem the_argument_from_completed_change_to_an_intermediate_location_needs_an_earlier_phase_at_neither_endpoint
    (Person Kind : Type)
    (finish : Person)
    (origin goal : Kind)
    (position : Person → Kind)
    (before : Person → Person → Prop)
    (intermediate : Kind → Prop)
    (prior : ∃ t, before t finish ∧ position t ≠ origin ∧ position t ≠ goal)
    (division : ∀ p, p ≠ origin → p ≠ goal → intermediate p)
    : ∃ t, before t finish ∧ intermediate (position t) := by
  obtain ⟨t,b,l,r⟩ := prior
  exact ⟨t,b,division _ l r⟩

/-- ST I. 53.2, co. Two intermediate positions in their order. -/
theorem a_continuous_path_across_two_prescribed_interior_positions_hits_the_lower_one_before_a_visit_to_the_higher_one
    (path : Real → Real)
    (start finish lower higher : Real)
    (ordered : start ≤ finish)
    (continuous : ContinuousOn path (Set.Icc start finish))
    (positions : path start < lower ∧ lower < higher ∧ higher < path finish)
    : ∃ u v, start < u ∧ u < v ∧ v < finish ∧ path u = lower ∧ path v = higher := by
  obtain ⟨v,sv,vf,hv⟩ := Aquinas.Supplement.a_continuous_bodily_trajectory_reaches_each_strictly_intermediate_position_at_an_interior_time path start finish higher ordered continuous ⟨lt_trans positions.1 positions.2.1,positions.2.2⟩
  have segment : ContinuousOn path (Set.Icc start v) := continuous.mono (Set.Icc_subset_Icc_right vf.le)
  obtain ⟨u,su,uv,hu⟩ := Aquinas.Supplement.a_continuous_bodily_trajectory_reaches_each_strictly_intermediate_position_at_an_interior_time path start v lower sv.le segment ⟨positions.1,hv.symm ▸ positions.2.1⟩
  exact ⟨u,v,su,uv,vf,hu,hv⟩

/-- ST I. 53.2, co. A palm moving over two palms. -/
theorem between_two_translations_of_a_body_one_palm_long_there_is_another_whose_two_ends_lie_strictly_between_the_corresponding_ends
    (a b : Real)
    (within : 0 ≤ a ∧ a < b ∧ b ≤ 1)
    : ∃ c : Real, a < c ∧ c < b ∧ a + 1 < c + 1 ∧ c + 1 < b + 1 ∧ 0 < c ∧ c < 1 := by
  refine ⟨(a+b)/2,?_⟩
  obtain ⟨h,k,l⟩ := within
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩

/-- ST I. 53.2, co. The restriction to one uninterrupted passage. -/
theorem a_continuous_return_to_the_initial_position_need_not_be_rest_throughout_the_intervening_time

    : ∃ f : Real → Real, Continuous f ∧ f 0 = f 2 ∧ f 1 ≠ f 0 := by
  refine ⟨fun t => t * (2-t),continuous_id.mul (continuous_const.sub continuous_id),?_⟩
  norm_num

/-- ST I. 53.2, co. Two stages suffice for a discontinuous example. -/
theorem a_two_stage_change_can_reach_its_destination_without_visiting_the_numerical_midpoint

    : ∃ f : Bool → Nat, f false = 0 ∧ f true = 2 ∧ ¬ (∃ t, f t = 1) := by
  refine ⟨fun b => if b then 2 else 0,rfl,rfl,?_⟩
  rintro ⟨t,h⟩
  cases t <;> contradiction

/-- ST I. 53.2, ad 1 The measure appropriate to the field. -/
theorem the_size_of_the_field_of_a_dimensionless_agent_can_be_positive_and_need_not_equal_the_size_of_the_agent
    (rangeLength agentMeasure : Nat)
    (rangePositive : 0 < rangeLength)
    (exempt : agentMeasure = 0)
    : rangeLength ≠ agentMeasure ∧ ¬ rangeLength = 0 := by omega

/-- ST I. 53.2, ad 2 Why an itinerary of thought is a different relation. -/
theorem the_persistence_of_the_thinkers_location_distinguishes_the_change_of_intentional_object_from_local_motion
    (Kind : Type)
    (early late : Kind)
    (subjectSite thoughtOf : Kind → Nat)
    (stays : subjectSite early = subjectSite late)
    (change : thoughtOf early ≠ thoughtOf late)
    : (subjectSite early = subjectSite late ∧ thoughtOf early ≠ thoughtOf late) ∧ ¬ (∀ t u, subjectSite t = subjectSite u → thoughtOf t = thoughtOf u) := by
  exact ⟨⟨stays,change⟩,Aquinas.Supplement.redirecting_attention_to_a_distant_place_can_leave_the_knower_at_one_unchanged_site Kind early late subjectSite thoughtOf stays change⟩

/-- ST I. 53.2, ad 3 Which argument receives the third reply. -/
theorem the_arrival_is_a_boundary_for_the_continuous_passage_and_a_member_of_the_sequence_for_the_discrete_passage
    (n : Nat)
    : n < n + 1 ∧ ¬ (∃ k : Nat, n < k ∧ k < n + 1) := by omega

end Aquinas.Prima
