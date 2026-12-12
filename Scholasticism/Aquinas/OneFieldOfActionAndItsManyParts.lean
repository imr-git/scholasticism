import Scholasticism.Aquinas.TwoWaysOfBeingPresentToABodilyPlace

namespace Aquinas.Prima

/-- ST I. 52.2, arg. 1 The whole soul and the perceived point. -/
theorem the_whole_soul_at_two_sites_and_a_local_impression_do_not_imply_two_independent_fields_of_angelic_action
    (Person Kind : Type)
    (point elsewhere : Person)
    (impression : Kind)
    (whole : Person → Prop)
    (occurs : Person → Kind → Prop)
    (perceived : Kind → Prop)
    (presence : ∀ x, whole x)
    (localEffect : occurs point impression)
    (limited : ¬ occurs elsewhere impression)
    (sensation : ∀ x e, whole x → occurs x e → perceived e)
    : (whole point ∧ whole elsewhere) ∧ (perceived impression ∧ point ≠ elsewhere ∧ ¬ (∀ r, occurs r impression)) := by
  have h := Lombard.the_whole_souls_awareness_of_a_local_impression_need_not_extend_the_impression_to_every_bodily_part point elsewhere impression whole occurs perceived presence localEffect limited sensation
  exact ⟨⟨presence _,presence _⟩,h.1,h.2.2,h.2.1⟩

/-- ST I. 52.2, arg. 1 Unequal activity and a whole subject. -/
theorem different_intensities_in_two_members_of_one_body_do_not_divide_the_wholly_present_soul_into_proportional_parts
    (Kind : Type)
    (first second : Kind)
    (whole member : Kind → Prop)
    (intensity : Kind → Nat)
    (presence : ∀ p, whole p)
    (variation : intensity first < intensity second)
    (parts : member first ∧ member second)
    : ((whole first ∧ whole second) ∧ first ≠ second) ∧ ¬ (∀ x y, member x → member y → intensity x = intensity y) := by
  have h := Lombard.unequal_degrees_of_operation_in_two_members_are_compatible_with_the_whole_souls_presence_in_each first second whole intensity presence variation
  exact ⟨⟨h.1,h.2.1⟩,fun uniform => (Nat.ne_of_lt variation) (uniform _ _ parts.1 parts.2)⟩

/-- ST I. 52.2, arg. 2 What follows from the parts of a continuous body. -/
theorem two_distinct_portions_of_a_continuous_assumed_body_yield_two_fields_only_if_portions_have_distinct_fields
    (Person Kind : Type)
    (left right : Person)
    (field : Person → Kind)
    (part : Person → Prop)
    (reached : Kind → Prop)
    (pieces : part left ∧ part right)
    (distinct : left ≠ right)
    (application : ∀ x, part x → reached (field x))
    (separation : ∀ x y, field x = field y → x = y)
    : ∃ p q, reached p ∧ reached q ∧ p ≠ q := by
  exact ⟨field left,field right,application _ pieces.1,application _ pieces.2,fun e => distinct (separation _ _ e)⟩

/-- ST I. 52.2, arg. 3 Sodom and the identity of the agent. -/
theorem the_destruction_of_several_places_yields_a_multiplace_messenger_only_if_one_angel_acts_immediately_in_each
    (Person Kind : Type)
    (messenger : Person)
    (first second : Kind)
    (acts present : Person → Kind → Prop)
    (locations : first ≠ second)
    (sameAgent : acts messenger first ∧ acts messenger second)
    (application : ∀ x p, acts x p → present x p)
    : ∃ p q, present messenger p ∧ present messenger q ∧ p ≠ q := by
  exact ⟨first,second,application _ _ sameAgent.1,application _ _ sameAgent.2,locations⟩

/-- ST I. 52.2, s. c. Heaven and earth in the contrary authority. -/
theorem the_two_commissions_in_damascene_make_the_presence_of_the_messenger_definite_without_a_material_barrier
    (Person Kind : Type)
    (above below : Person)
    (home mission : Kind)
    (present : Person → Kind → Prop)
    (materialBarrier : Kind → Prop)
    (homeState : present above home ∧ ¬ present below home)
    (sent : present below mission ∧ ¬ present above mission)
    (openWay : ¬ materialBarrier mission)
    : (above ≠ below ∧ home ≠ mission) ∧ (¬ materialBarrier mission ∧ ¬ (∀ p, present p mission)) := by
  exact ⟨⟨fun e => homeState.2 (e ▸ homeState.1),fun e => homeState.2 (e ▸ sent.1)⟩,openWay,fun all => sent.2 (all _)⟩

/-- ST I. 52.2, co. Why finitude alone does not count the fields. -/
theorem a_finite_two_member_range_exposes_the_extra_premise_between_finite_power_and_one_immediate_field

    : (∃ p q : Nat, p < 2 ∧ q < 2 ∧ p ≠ q) ∧ (∀ p : Nat, p < 2 → p = 0 ∨ p = 1) := by
  exact ⟨⟨0,1,by decide,by decide,by decide⟩,by omega⟩

/-- ST I. 52.2, co. The unity condition. -/
theorem one_field_determined_by_the_angels_immediate_application_excludes_a_second_different_field
    (Person Kind : Type)
    (angel : Person)
    (here : Kind)
    (located immediate : Person → Kind → Prop)
    (field : Person → Kind)
    (present : located angel here)
    (action : ∀ x p, located x p → immediate x p)
    (determined : ∀ x p, immediate x p → p = field x)
    : (∀ p, located angel p → p = here) ∧ ¬ (∃ p q, located angel p ∧ located angel q ∧ p ≠ q) := by
  have unique := one_immediate_field_of_angelic_action Person Kind angel located immediate field action determined
  exact ⟨fun p hp => unique p here hp present,fun ⟨p,q,hp,hq,n⟩ => n (unique p q hp hq)⟩

/-- ST I. 52.2, co. A point within quantity and a nature outside quantity. -/
theorem the_indivisibility_of_a_geometric_point_and_the_indivisibility_of_a_spirit_diverge_on_position
    (Kind : Type)
    (point angel : Kind)
    (indivisible positioned extendedTarget : Kind → Prop)
    (geometry : indivisible point ∧ positioned point)
    (spirit : indivisible angel ∧ ¬ positioned angel)
    (field : extendedTarget angel)
    : (point ≠ angel ∧ (indivisible angel ∧ extendedTarget angel)) ∧ ¬ (∀ x, indivisible x → positioned x) := by
  exact ⟨⟨fun e => spirit.2 (e ▸ geometry.2),spirit.1,field⟩,fun all => spirit.2 (all _ spirit.1)⟩

/-- ST I. 52.2, co. Two limits on the astronomical comparison. -/
theorem a_mover_related_to_the_starting_site_of_one_sphere_need_not_be_present_at_every_site_or_move_every_sphere_immediately
    (Person Kind : Type)
    (east west : Person)
    (first second : Kind)
    (present : Person → Prop)
    (movesImmediately : Kind → Prop)
    (site : present east ∧ ¬ present west)
    (spheres : movesImmediately first ∧ ¬ movesImmediately second)
    : (east ≠ west ∧ first ≠ second) ∧ (¬ (∀ p, present p) ∧ ¬ (∀ s, movesImmediately s)) := by
  exact ⟨⟨fun e => site.2 (e ▸ site.1),fun e => spheres.2 (e ▸ spheres.1)⟩,fun all => site.2 (all _),fun all => spheres.2 (all _)⟩

/-- ST I. 52.2, co. Three modes of presence. -/
theorem the_body_the_angel_and_god_exemplify_three_different_distributions_of_measure_and_local_limitation
    (Person Kind : Type)
    (body angel god : Person)
    (house other : Kind)
    (measured : Person → Prop)
    (present : Person → Kind → Prop)
    (bodily : measured body)
    (angels : ¬ measured angel ∧ present angel house ∧ ¬ present angel other)
    (divine : ¬ measured god ∧ (∀ p, present god p))
    : (body ≠ angel ∧ body ≠ god ∧ angel ≠ god) ∧ ¬ (∀ x, ¬ measured x → (∀ p, present x p)) := by
  exact ⟨⟨fun e => angels.1 (e ▸ bodily),fun e => divine.1 (e ▸ bodily),fun e => angels.2.2 (e ▸ divine.2 other)⟩,fun all => angels.2.2 (all _ angels.1 _)⟩

/-- ST I. 52.2, ad 1 Counting the whole reached by the angel’s power. -/
theorem two_points_within_a_single_affected_continuum_can_belong_to_one_immediate_field
    (Person Kind : Type)
    (left right : Person)
    (whole : Kind)
    (inBody : Person → Prop)
    (field : Person → Kind)
    (different : left ≠ right)
    (parts : inBody left ∧ inBody right)
    (unity : ∀ x, inBody x → field x = whole)
    : (left ≠ right ∧ field left = field right) ∧ ¬ (∀ x y, field x = field y → x = y) := by
  have same := (unity _ parts.1).trans (unity _ parts.2).symm
  exact ⟨⟨different,same⟩,fun injective => different (injective _ _ same)⟩

end Aquinas.Prima
