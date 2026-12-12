import Scholasticism.Aquinas.TheEmpyreanAlreadyPossessedAndTheHeightDesiredInIsaiah

namespace Aquinas.Prima

/-- ST I. 70.1, arg. 1 A fourth-day origin and incorruptibility. -/
theorem a_luminary_whose_matter_cannot_bear_an_alien_substantial_form_cannot_first_receive_its_own_form_after_that_matter_was_already_present
    (Kind : Type)
    (prior : Kind)
    (matter form : Kind → Prop)
    (namedDay : Kind → Nat)
    (firstMatter : matter prior)
    (intrinsic : ∀ t, matter t → form t)
    (before : namedDay prior < 4)
    : (form prior ∧ namedDay prior < 4) ∧ ¬ (∀ t, form t → 4 ≤ namedDay t) := by
  have h := intrinsic _ firstMatter
  exact ⟨⟨h,before⟩,fun law => (Nat.not_le_of_lt before) (law _ h)⟩

/-- ST I. 70.1, arg. 2 Light and its vessel. -/
theorem the_presence_of_first_day_light_implies_an_already_complete_luminary_only_on_the_objectors_vessel_assumption
    (Kind : Type)
    (first : Kind)
    (light completeLuminary : Kind → Prop)
    (dayOne : light first)
    (vessel : ∀ t, light t → completeLuminary t)
    : completeLuminary first ∧ (¬ completeLuminary first → ¬ (∀ t, light t → completeLuminary t)) := by
  exact ⟨vessel _ dayOne,fun n h => n (h _ dayOne)⟩

/-- ST I. 70.1, arg. 3 Planting and setting. -/
theorem the_analogy_with_rooted_plants_dates_the_stars_with_the_firmament_only_if_placement_always_entails_simultaneous_formation
    (Kind : Type)
    (plant earth star sky : Kind)
    (fixedIn : Kind → Kind → Prop)
    (date : Kind → Nat)
    (examples : fixedIn plant earth ∧ fixedIn star sky)
    (comparison : ∀ x y, fixedIn x y → date x = date y)
    : (date plant = date earth ∧ date star = date sky) ∧ (date star ≠ date sky → ¬ (∀ x y, fixedIn x y → date x = date y)) := by
  exact ⟨⟨comparison _ _ examples.1,comparison _ _ examples.2⟩,fun n law => n (law _ _ examples.2)⟩

/-- ST I. 70.1, arg. 4 Does the sun precede plants?. -/
theorem the_priority_of_a_cause_would_exclude_fourth_day_sunlight_as_the_indispensable_origin_of_third_day_plants
    (sunDate plantDate : Nat)
    (indispensableOriginalCause : Prop)
    (solar : sunDate = 4)
    (plants : plantDate = 3)
    (priority : indispensableOriginalCause → sunDate ≤ plantDate)
    : ¬ indispensableOriginalCause := by
  intro h
  have k := priority h
  omega

/-- ST I. 70.1, arg. 5 Great and greater. -/
theorem a_star_larger_than_the_moon_would_displace_the_moon_only_if_greatness_in_genesis_is_a_ranking_by_intrinsic_size
    (Kind : Type)
    (moon star : Kind)
    (size : Kind → Nat)
    (greatestNamed : Kind → Prop)
    (comparison : size moon < size star)
    (criterion : ∀ x, greatestNamed x → (∀ y, size y ≤ size x))
    : ¬ greatestNamed moon ∧ ¬ (∀ y, size y ≤ size moon) := by
  have n := Nat.not_le_of_lt comparison
  exact ⟨fun h => n (criterion _ h _),fun all => n (all _)⟩

/-- ST I. 70.1, s. c. Two lights in one work. -/
theorem genesis_places_the_sun_and_moon_in_the_same_fourth_day_unit
    (Kind : Type)
    (sun moon : Kind)
    (day : Kind → Nat)
    (dayRuler : Kind → Prop)
    (closure : day sun = 4 ∧ day moon = 4)
    (offices : dayRuler sun ∧ ¬ dayRuler moon)
    : (day sun = day moon ∧ sun ≠ moon) ∧ ¬ (∀ x y, day x = day y → (dayRuler x ↔ dayRuler y)) := by
  have d := closure.1.trans closure.2.symm
  exact ⟨⟨d,fun e => offices.2 (e ▸ offices.1)⟩,fun all => offices.2 ((all _ _ d).1 offices.1)⟩

/-- ST I. 70.1, co. Creation, distinction, and adornment. -/
theorem a_work_can_be_complete_in_its_intrinsic_parts_before_receiving_a_distinct_mobile_adornment
    (Kind : Type)
    (part garment : Kind)
    (perfects adorns intrinsic : Kind → Prop)
    (internal : perfects part ∧ intrinsic part)
    (dress : adorns garment ∧ ¬ intrinsic garment)
    : (perfects part ∧ adorns garment ∧ part ≠ garment) ∧ ¬ (∀ x, adorns x → intrinsic x) := by
  exact ⟨⟨internal.1,dress.1,fun e => dress.2 (e ▸ internal.2)⟩,fun law => dress.2 (law _ dress.1)⟩

/-- ST I. 70.1, co. A correspondence between two sets of three days. -/
theorem the_fifth_day_can_adorn_both_water_and_air_between_the_fourth_day_lights_and_the_sixth_day_land_animals
    (Kind : Type)
    (sky air water earth : Kind)
    (adorned : Kind → Nat)
    (fourth : adorned sky = 4)
    (fifth : adorned air = 5 ∧ adorned water = 5)
    (sixth : adorned earth = 6)
    (different : air ≠ water)
    : ((adorned sky < adorned air ∧ adorned water < adorned earth) ∧ adorned air = adorned water) ∧ ¬ (∀ x y, adorned x = adorned y → x = y) := by
  have h := Lombard.the_three_days_of_adornment_can_furnish_four_distinct_regions_because_air_and_water_receive_their_ornaments_on_one_day sky air water earth adorned fourth fifth sixth different
  exact ⟨⟨h.1,h.2.1.2⟩,h.2.2⟩

/-- ST I. 70.1, co. Let there be lights and let the earth bring forth. -/
theorem the_firmament_lacks_the_generative_power_attributed_to_earth_and_so_the_reading_of_plants_in_their_causes_does_not_delay_the_actual_lights
    (Kind : Type)
    (sky lamp earth plant : Kind)
    (issued canProduce : Kind → Kind → Prop)
    (actual : Kind → Prop)
    (alternatives : actual lamp ∨ issued sky lamp)
    (principle : ∀ x y, issued x y → canProduce x y)
    (celestial : ¬ canProduce sky lamp)
    (terrestrial : canProduce earth plant)
    : (actual lamp ∧ ¬ issued sky lamp) ∧ canProduce earth plant := by
  have h := the_firmament_cannot_produce_its_luminaries Kind sky lamp issued canProduce actual alternatives principle celestial
  exact ⟨⟨h,fun generated => celestial (principle _ _ generated)⟩,terrestrial⟩

/-- ST I. 70.1, ad 1 The alternatives for celestial matter. -/
theorem a_fourth_day_endowment_does_not_imply_an_alien_substantial_form_in_the_suns_matter_at_creation
    (Kind : Type)
    (sun : Kind)
    (alienForm laterSubstantial laterOffice : Kind → Prop)
    (incorruptible : ¬ alienForm sun)
    (materialChange : ∀ x, laterSubstantial x → alienForm x)
    (narrative : laterSubstantial sun ∨ laterOffice sun)
    : (laterOffice sun ∧ ¬ laterSubstantial sun) ∧ ¬ alienForm sun := by
  have h := the_incorruptible_fifth_body_rules_out_earlier_matter_under_an_alien_form_while_leaving_room_for_a_later_condition Kind sun alienForm laterSubstantial laterOffice incorruptible materialChange narrative
  exact ⟨⟨h.1.2,h.1.1⟩,h.2⟩

/-- ST I. 70.1, ad 2 Two senses of first-day light. -/
theorem the_same_source_can_illuminate_generally_before_receiving_the_determinate_power_used_to_count_the_fourth_day
    (Kind Person : Type)
    (first fourth : Kind)
    (sunAt : Kind → Person)
    (general determinate : Kind → Prop)
    (same : sunAt first = sunAt fourth)
    (earlier : general first ∧ ¬ determinate first)
    (later : general fourth ∧ determinate fourth)
    : (general first ∧ general fourth ∧ first ≠ fourth) ∧ ¬ (∀ t, general t → determinate t) := by
  have h := general_illumination_on_the_first_day_can_precede_the_particular_solar_operations_of_the_fourth_without_a_second_solar_substance Kind Person first fourth sunAt general determinate same earlier later
  exact ⟨⟨earlier.1,later.1,h.1.2⟩,h.2.2⟩

/-- ST I. 70.1, ad 3 Placed in the firmament. -/
theorem placing_adam_in_paradise_gives_a_scriptural_counterexample_to_inferring_immobility_from_the_verb_of_placement
    (Kind : Type)
    (adam lamp : Kind)
    (placed movable : Kind → Prop)
    (scripture : placed adam ∧ movable adam)
    (stars : placed lamp)
    : (placed lamp ∧ placed adam ∧ movable adam) ∧ ¬ (∀ x, placed x → ¬ movable x) := by
  exact ⟨⟨stars,scripture.1,scripture.2⟩,fun law => law _ scripture.1 scripture.2⟩

/-- ST I. 70.1, ad 4 Creator, farmer, and sun. -/
theorem making_an_indispensable_origin_prior_and_allowing_later_solar_cooperation_are_compatible_in_the_plant_example
    (seedDate sunDate : Nat)
    (originating assistsLater : Prop)
    (order : seedDate < sunDate)
    (sourceRule : originating → sunDate ≤ seedDate)
    (cooperation : assistsLater)
    : (¬ originating ∧ assistsLater) ∧ ¬ (assistsLater → originating) := by
  have n := fun h => (Nat.not_le_of_lt order) (sourceRule h)
  exact ⟨⟨n,cooperation⟩,fun all => n (all cooperation)⟩

/-- ST I. 70.1, ad 5 Different comparisons of greatness. -/
theorem a_physically_smaller_moon_can_be_greater_in_appearance_and_in_the_effect_perceived_on_earth
    (Kind : Type)
    (moon star : Kind)
    (intrinsic apparent effectHere : Kind → Nat)
    (measures : intrinsic moon < intrinsic star ∧ apparent star < apparent moon ∧ effectHere star < effectHere moon)
    : (intrinsic moon < intrinsic star ∧ apparent star < apparent moon ∧ effectHere star < effectHere moon) ∧ ¬ (∀ x y, intrinsic x < intrinsic y → apparent x ≤ apparent y) := by
  exact ⟨measures,fun law => (Nat.not_le_of_lt measures.2.1) (law _ _ measures.1)⟩

/-- ST I. 70.1, ad 3 The apparent motion and the motion of its carrier. -/
theorem two_different_motions_of_the_carrier_can_yield_the_same_observed_motion_of_a_luminary
    (carried intrinsic : Nat)
    (ownMotion : 0 < intrinsic)
    : ((carried + intrinsic) + 0 = carried + intrinsic) ∧ carried ≠ carried + intrinsic ∧ 0 ≠ intrinsic := by
  omega

end Aquinas.Prima
