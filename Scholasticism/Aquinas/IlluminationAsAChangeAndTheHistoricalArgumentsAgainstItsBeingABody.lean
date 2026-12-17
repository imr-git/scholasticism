import Scholasticism.Aquinas.TheInitialMeaningAndExtendedUseOfLight

namespace Aquinas.Prima

/-- ST I. 67.2, arg. 1 What Augustine ranks. -/
theorem first_place_among_bodies_implies_that_light_is_a_body_only_when_the_subject_ranked_is_illumination_itself
    (Kind : Type)
    (ranked illumination : Kind)
    (firstAmongBodies body : Kind → Prop)
    (augustine : firstAmongBodies ranked)
    (classMember : ∀ x, firstAmongBodies x → body x)
    (reading : ranked = illumination)
    : body illumination ∧ (¬ body illumination → ranked ≠ illumination) := by
  have h := classMember _ augustine
  exact ⟨reading ▸ h,fun n e => n (e ▸ h)⟩

/-- ST I. 67.2, arg. 2 A dialectical example about fire. -/
theorem the_species_of_fire_example_would_classify_illumination_as_a_body_if_it_uses_the_same_sense_of_light
    (Kind : Type)
    (light : Kind)
    (speciesOfFire fireKind body : Kind → Prop)
    (topics : speciesOfFire light)
    (species : ∀ x, speciesOfFire x → fireKind x)
    (corporeal : ∀ x, fireKind x → body x)
    : fireKind light ∧ body light := by
  have f := species _ topics
  exact ⟨f,corporeal _ f⟩

/-- ST I. 67.2, arg. 3 The lamps in one room. -/
theorem words_for_the_meeting_and_separation_of_rays_imply_that_rays_are_bodies_only_if_each_such_use_is_local_motion_of_a_subject
    (Kind : Type)
    (ray : Kind)
    (reflected meets body : Kind → Prop)
    (observation : reflected ray ∧ meets ray)
    (exclusive : ∀ x, reflected x ∨ meets x → body x)
    : body ray ∧ (¬ body ray → ¬ (∀ x, reflected x ∨ meets x → body x)) := by
  have w : reflected ray ∨ meets ray := Or.inl observation.1
  exact ⟨exclusive _ w,fun n all => n (all _ w)⟩

/-- ST I. 67.2, s. c. One illuminated region. -/
theorem illuminated_air_and_its_light_cannot_both_be_distinct_bodies_if_each_place_admits_only_one_natural_body
    (Person Kind : Type)
    (air light : Person)
    (region : Kind)
    (occupies : Person → Kind → Prop)
    (body : Person → Prop)
    (airBody : body air)
    (distinct : light ≠ air)
    (together : occupies light region ∧ occupies air region)
    (natural : ∀ a b r, body a → body b → occupies a r → occupies b r → a = b)
    : (occupies light region ∧ occupies air region ∧ body air) ∧ ¬ body light := by
  have n := light_and_air_in_a_common_place Person Kind light air region occupies body airBody distinct together natural
  exact ⟨⟨together.1,together.2,airBody⟩,n⟩

/-- ST I. 67.2, co. The place argument. -/
theorem two_contiguous_bodies_require_distinguishable_situations_which_identity_of_place_would_remove
    (Kind : Type)
    (light air : Kind)
    (position : Kind → Kind)
    (adjoining : Kind → Kind → Prop)
    (body : Kind → Prop)
    (common : position light = position air)
    (proposed : body light → adjoining light air)
    (contact : ∀ x y, adjoining x y → position x ≠ position y)
    : ¬ adjoining light air ∧ ¬ body light := by
  have n := fun h => contact _ _ h common
  exact ⟨n,fun h => n (proposed h)⟩

/-- ST I. 67.2, co. The intermediate arrival. -/
theorem a_locally_moving_body_must_arrive_at_the_middle_before_the_end_and_so_cannot_illuminate_both_at_one_instant_under_that_model
    (Kind : Type)
    (trajectory : Kind)
    (midTime endTime : Kind → Nat)
    (localMotion : Kind → Prop)
    (motion : ∀ c, localMotion c → midTime c < endTime c)
    (instantaneous : midTime trajectory = endTime trajectory)
    : ¬ localMotion trajectory ∧ ¬ (∃ c, localMotion c ∧ midTime c = endTime c) := by
  exact ⟨fun h => (Nat.ne_of_lt (motion _ h)) instantaneous,fun ⟨c,h,e⟩ => (Nat.ne_of_lt (motion _ h)) e⟩

/-- ST I. 67.2, co. What an unobserved delay warrants. -/
theorem a_delay_too_small_for_an_observer_to_distinguish_can_still_be_strictly_positive
    (delay threshold : Nat)
    (detectable : Nat → Prop)
    (positive : 0 < delay)
    (small : delay < threshold)
    (detection : ∀ d, detectable d → threshold ≤ d)
    : (delay ≠ 0 ∧ ¬ detectable delay) ∧ ¬ (∀ d, ¬ detectable d → d = 0) := by
  have n := fun h => (Nat.not_le_of_lt small) (detection _ h)
  have d := Nat.ne_of_gt positive
  exact ⟨⟨d,n⟩,fun all => d (all _ n)⟩

/-- ST I. 67.2, co. The directions of illumination. -/
theorem illumination_in_different_directions_is_incompatible_with_one_unique_natural_direction_of_a_locally_translated_body
    (Kind : Type)
    (first second : Kind)
    (reached : Kind → Prop)
    (naturalBodilyCourse : Prop)
    (directions : reached first ∧ reached second ∧ first ≠ second)
    (unique : naturalBodilyCourse → (∀ x y, reached x → reached y → x = y))
    : ¬ naturalBodilyCourse ∧ (∃ x y, reached x ∧ reached y ∧ x ≠ y) := by
  exact ⟨fun h => directions.2.2 (unique h _ _ directions.1 directions.2.1),⟨first,second,directions⟩⟩

/-- ST I. 67.2, co. What would replace the body of light?. -/
theorem material_corruption_would_require_a_successor_form_for_the_supposed_body_of_light_when_the_medium_grows_dark
    (Kind : Type)
    (light darkness : Kind)
    (successor : Kind → Kind → Prop)
    (corporealCorruption body : Kind → Prop)
    (substantial : ∀ x, corporealCorruption x → (∃ y, successor x y ∧ body y))
    (candidate : ∀ y, successor light y → y = darkness)
    (privation : ¬ body darkness)
    : ¬ corporealCorruption light := by
  intro h
  obtain ⟨y,s,c⟩ := substantial _ h
  exact privation (candidate _ s ▸ c)

/-- ST I. 67.2, co. The candle and the screen. -/
theorem screening_a_candle_excludes_the_recollection_of_a_conserved_body_of_light_if_recollection_would_increase_nearby_brightness
    (before after : Nat)
    (gathered darkRoom : Prop)
    (screen : darkRoom)
    (concentration : gathered → before < after)
    (observation : after ≤ before)
    : (darkRoom ∧ ¬ gathered) ∧ ¬ (darkRoom → gathered) := by
  have n := fun h => (Nat.not_lt_of_ge observation) (concentration h)
  exact ⟨⟨screen,n⟩,fun all => n (all screen)⟩

/-- ST I. 67.2, ad 1 The luminous body and its light. -/
theorem the_fire_ranked_first_among_elements_and_the_light_present_in_air_are_distinct_referents_for_the_same_name
    (Kind : Type)
    (fire illumination : Kind)
    (body calledLight : Kind → Prop)
    (element : body fire ∧ calledLight fire)
    (quality : calledLight illumination ∧ ¬ body illumination)
    : (calledLight fire ∧ calledLight illumination ∧ fire ≠ illumination) ∧ ¬ (∀ x, calledLight x → body x) := by
  exact ⟨⟨element.2,quality.1,fun e => quality.2 (e ▸ element.1)⟩,fun all => quality.2 (all _ quality.1)⟩

/-- ST I. 67.2, ad 2 Aristotle in two inquiries. -/
theorem a_dialectical_example_concerning_fire_does_not_override_a_different_physical_account_of_illumination
    (Kind : Type)
    (dialectic inquiry : Kind)
    (usesAsPlausible affirmsBody : Kind → Prop)
    (logical : usesAsPlausible dialectic)
    (physical : ¬ affirmsBody inquiry)
    : (usesAsPlausible dialectic ∧ ¬ affirmsBody inquiry) ∧ ¬ (∀ x y, usesAsPlausible x → affirmsBody y) := by
  exact ⟨⟨logical,physical⟩,fun all => physical (all _ _ logical)⟩

/-- ST I. 67.2, ad 3 The vocabulary of motion. -/
theorem a_term_applied_first_to_change_of_place_can_describe_an_alteration_without_making_the_change_locally_bodily
    (Kind : Type)
    (heating : Kind)
    (alteration usesLocalTerm isTranslation : Kind → Prop)
    (change : alteration heating ∧ usesLocalTerm heating)
    (contrast : ∀ x, alteration x → ¬ isTranslation x)
    : (usesLocalTerm heating ∧ ¬ isTranslation heating) ∧ ¬ (∀ x, usesLocalTerm x → isTranslation x) := by
  have n := contrast _ change.1
  exact ⟨⟨change.2,n⟩,fun all => n (all _ change.2)⟩

end Aquinas.Prima
