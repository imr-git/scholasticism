import Scholasticism.Aquinas.SupplementTheLightOfHeaven

namespace Aquinas.Supplement

/-- ST Suppl. 91.4, arg. 1 Qualities proper to each body. -/
theorem the_analogy_from_the_heavens_to_the_elements_tracks_proper_qualities_only_under_a_specific_rule_of_renewal
    (Kind : Type)
    (heat light : Kind)
    (proper intensified : Kind → Prop)
    (examples : proper heat ∧ proper light)
    (analogy : ∀ k, proper k → intensified k)
    : intensified heat ∧ intensified light := ⟨analogy _ examples.1,analogy _ examples.2⟩

/-- ST Suppl. 91.4, arg. 2 Rare air and dense earth. -/
theorem one_uniform_optical_requirement_would_exclude_air_and_earth_for_different_reasons
    (Kind : Type)
    (air earth : Kind)
    (bright compact permeable : Kind → Prop)
    (airRare : ¬ compact air)
    (earthDense : ¬ permeable earth)
    (requirement : ∀ k, bright k → compact k ∧ permeable k)
    : ¬ bright air ∧ ¬ bright earth := ⟨fun h => airRare (requirement _ h).1,fun h => earthDense (requirement _ h).2⟩

/-- ST Suppl. 91.4, arg. 3 The location of the damned. -/
theorem darkness_in_one_region_refutes_universal_local_illumination_only
    (Kind : Type)
    (prison : Kind)
    (earthly dark lit : Kind → Prop)
    (location : earthly prison ∧ dark prison)
    (exclusion : ∀ k, dark k → ¬ lit k)
    : ¬ (∀ k, earthly k → lit k) := fun h => exclusion _ location.2 (h _ location.1)

/-- ST Suppl. 91.4, arg. 4 Light and the measure of heat. -/
theorem enhanced_light_would_violate_a_thermal_limit_only_if_the_former_relation_between_light_and_heat_persists
    (limit heat : Nat)
    (brighter : Prop)
    (measure : heat ≤ limit)
    (coupling : brighter → limit < heat)
    : ¬ brighter := fun h => (Nat.not_le_of_lt (coupling h)) measure

/-- ST Suppl. 91.4, arg. 5 Harmonic order. -/
theorem raising_one_member_of_a_pair_alone_changes_the_old_equality_relation
    (a b : Nat)
    (tuned : a = b)
    : a+1 ≠ b := by omega

/-- ST Suppl. 91.4, s. c. 1 The two nouns in Revelation 21.1. -/
theorem a_common_mode_of_renewal_transfers_brightness_from_the_promised_new_heaven_to_the_promised_new_earth
    (Kind : Type)
    (sky earth : Kind)
    (newState lit : Kind → Prop)
    (revelation : newState sky ∧ newState earth)
    (skyBright : lit sky)
    (commonMode : ∀ x y, newState x → newState y → lit x → lit y)
    : lit earth := commonMode _ _ revelation.1 revelation.2 skyBright

/-- ST Suppl. 91.4, s. c. 2 The gloss on the service of creation. -/
theorem service_as_the_ground_of_a_gift_can_apply_to_lower_and_higher_bodies_alike
    (Kind : Type)
    (upper lower : Kind)
    (serves bright : Kind → Prop)
    (commonOffice : serves upper ∧ serves lower)
    (gift : ∀ k, serves k → bright k)
    : bright upper ∧ bright lower := ⟨gift _ commonOffice.1,gift _ commonOffice.2⟩

/-- ST Suppl. 91.4, s. c. 3 From the body’s elements to their wholes. -/
theorem the_element_whole_receives_brightness_from_a_glorified_constituent_only_under_a_part_to_whole_principle
    (Kind : Type)
    (body part whole : Kind)
    (inBody inElement : Kind → Kind → Prop)
    (bright : Kind → Prop)
    (location : inBody part body ∧ inElement part whole)
    (glory : bright body)
    (down : ∀ x y, inBody x y → bright y → bright x)
    (up : ∀ x y, inElement x y → bright x → bright y)
    : bright whole := up _ _ location.2 (down _ _ location.1 glory)

/-- ST Suppl. 91.4, co. The common basis of the analogy. -/
theorem analogy_with_the_angels_transfers_perfection_only_in_the_respect_shared_by_upper_and_lower_bodies
    (Kind : Type)
    (earth water air fire : Kind)
    (sharesLight perfected : Kind → Prop)
    (affinities : sharesLight earth ∧ sharesLight water ∧ sharesLight air ∧ sharesLight fire)
    (parallel : ∀ k, sharesLight k → perfected k)
    : perfected earth ∧ perfected water ∧ perfected air ∧ perfected fire := ⟨parallel _ affinities.1,parallel _ affinities.2.1,parallel _ affinities.2.2.1,parallel _ affinities.2.2.2⟩

/-- ST Suppl. 91.4, ad 1 A visible sign and the limits of the senses. -/
theorem vision_can_retain_delight_from_more_light_when_the_source_of_its_harm_is_absent
    (Kind : Type)
    (eye : Kind)
    (weak suffers delights : Kind → Prop)
    (renewed : ¬ weak eye)
    (sign : delights eye)
    (limit : ∀ k, suffers k → weak k)
    : delights eye ∧ ¬ suffers eye := ⟨sign,fun h => renewed (limit _ h)⟩

/-- ST Suppl. 91.4, ad 2 Air as illuminated and earth as luminous at its surface. -/
theorem the_optical_distinction_between_natural_emission_and_an_added_gift_applies_to_the_earths_surface
    (Kind : Type)
    (earth : Kind)
    (fromParts permeable fromGlory luminous : Kind → Prop)
    (natural : ∀ k, fromParts k → permeable k)
    (dense : ¬ permeable earth)
    (gift : fromGlory earth)
    (visibility : ∀ k, fromGlory k → luminous k)
    : ¬ fromParts earth ∧ luminous earth := a_restriction_on_naturally_produced_light_does_not_exclude_brightness_from_another_cause _ _ _ _ _ _ natural dense gift visibility

/-- ST Suppl. 91.4, ad 3 Two readings of exterior darkness. -/
theorem surface_brightness_and_local_darkness_can_coexist_and_light_can_be_selective_by_object
    (Kind : Type)
    (surface prison fire good : Kind)
    (lit visible : Kind → Prop)
    (firstReading : lit surface ∧ ¬ lit prison)
    (secondReading : visible fire ∧ ¬ visible good)
    : surface ≠ prison ∧ fire ≠ good := ⟨fun h => firstReading.2 (h ▸ firstReading.1),fun h => secondReading.2 (h ▸ secondReading.1)⟩

/-- ST Suppl. 91.4, ad 4 A qualified physical premise. -/
theorem inalterability_blocks_an_increase_of_heat_without_blocking_a_gain_in_luminosity
    (Kind : Type)
    (element : Kind)
    (luminous alterable heats : Kind → Prop)
    (futureState : luminous element ∧ ¬ alterable element)
    (thermal : ∀ k, heats k → alterable k)
    : luminous element ∧ ¬ heats element := ⟨futureState.1,fun h => futureState.2 (thermal _ h)⟩

/-- ST Suppl. 91.4, ad 5 What preserves harmony. -/
theorem coordinated_improvement_can_preserve_order_and_the_intervals_between_elements
    (lower upper increment : Nat)
    : (lower + increment ≤ upper + increment ↔ lower ≤ upper) ∧ ((upper + increment) - (lower + increment) = upper - lower) := by omega

end Aquinas.Supplement
