import Scholasticism.Aquinas.SupplementTimeOfMotion

namespace Aquinas.Supplement

/-- ST Suppl. 85.1, arg. 1 Avicenna on luminous bodies. -/
theorem an_opaque_constituent_would_exclude_glorious_light_only_if_avicennas_natural_condition_governed_it
    (Kind : Type)
    (bone : Kind)
    (bright transparent : Kind → Prop)
    (earthy : ¬ transparent bone)
    (universal : ∀ k, bright k → transparent k)
    : ¬ bright bone := fun h => earthy (universal _ h)

/-- ST Suppl. 85.1, arg. 2 Gregory’s vessel of gold and glass. -/
theorem visible_inner_structure_would_exclude_luminosity_if_every_luminous_body_hid_what_lies_behind_it
    (Kind : Type)
    (person : Kind)
    (bright interiorHidden : Kind → Prop)
    (gregory : ¬ interiorHidden person)
    (obstruction : ∀ k, bright k → interiorHidden k)
    : ¬ bright person := fun h => gregory (obstruction _ h)

/-- ST Suppl. 85.1, arg. 3 Augustine’s account of bodily beauty. -/
theorem preserving_colour_would_exclude_added_radiance_only_under_a_mutual_exclusion_rule
    (Kind : Type)
    (body : Kind)
    (beautiful coloured bright : Kind → Prop)
    (beauty : beautiful body)
    (colourOfBeauty : ∀ k, beautiful k → coloured k)
    (contrast : ∀ k, coloured k → ¬ bright k)
    : coloured body ∧ ¬ bright body := ⟨colourOfBeauty _ beauty,contrast _ (colourOfBeauty _ beauty)⟩

/-- ST Suppl. 85.1, arg. 4 Different dispositions of eyes and hands. -/
theorem uniform_radiance_is_incompatible_with_different_responses_only_if_uniformity_is_required_of_the_gift
    (Kind : Type)
    (eye hand : Kind)
    (level : Kind → Nat)
    (hasGift : Prop)
    (disposition : level hand < level eye)
    (uniformity : hasGift → level hand = level eye)
    : ¬ hasGift := fun h => Nat.ne_of_lt disposition (uniformity h)

/-- ST Suppl. 85.1, s. c. 1 Sun and sparks. -/
theorem the_scriptural_comparisons_specify_radiance_of_the_just_without_specifying_an_equal_degree
    (Person : Type)
    (witness : Person)
    (just likeSun radiates : Person → Prop)
    (subject : just witness)
    (matthew : ∀ p, just p → likeSun p)
    (signification : ∀ p, likeSun p → radiates p)
    : ∃ p, just p ∧ radiates p := ⟨witness,subject,signification _ (matthew _ subject)⟩

/-- ST Suppl. 85.1, s. c. 2 Reading 1 Corinthians 15.43 in its context. -/
theorem pauls_stellar_context_supports_the_radiance_reading_of_raised_in_glory
    (Person : Type)
    (saint : Person)
    (raisedGlorious comparedToStar luminous : Person → Prop)
    (paul : raisedGlorious saint)
    (context : ∀ x, raisedGlorious x → comparedToStar x)
    (comparison : ∀ x, comparedToStar x → luminous x)
    : luminous saint := comparison _ (context _ paul)

/-- ST Suppl. 85.1, co. Reception according to the mode of the recipient. -/
theorem a_strict_order_from_merit_through_the_souls_glory_to_bodily_brightness_preserves_differences
    (Person : Type)
    (first second : Person)
    (merit soulGlory bodyLight : Person → Nat)
    (rank : merit first < merit second)
    (spiritual : ∀ x y, merit x < merit y → soulGlory x < soulGlory y)
    (overflow : ∀ x y, soulGlory x < soulGlory y → bodyLight x < bodyLight y)
    : soulGlory first < soulGlory second ∧ bodyLight first < bodyLight second := ⟨spiritual _ _ rank,overflow _ _ (spiritual _ _ rank)⟩

/-- ST Suppl. 85.1, co. The fifth essence revisited. -/
theorem the_recurrent_celestial_cause_is_unavailable_for_brightness_given_the_prior_compositional_argument
    (celestial dominance celestialCause : Prop)
    (composition : ¬ celestial)
    (explanation : celestialCause → dominance)
    (means : dominance → celestial)
    : ¬ celestialCause := the_fifth_element_proposal_for_agility_inherits_the_constituent_objection_already_applied_to_subtlety celestial dominance celestialCause composition explanation means

/-- ST Suppl. 85.1, ad 1 The scope of Avicenna’s principle. -/
theorem a_restriction_on_naturally_produced_light_does_not_exclude_brightness_from_another_cause
    (Kind : Type)
    (body : Kind)
    (lightFromParts permeable radianceFromGlory luminous : Kind → Prop)
    (naturalRule : ∀ k, lightFromParts k → permeable k)
    (physical : ¬ permeable body)
    (gift : radianceFromGlory body)
    (manifestation : ∀ k, radianceFromGlory k → luminous k)
    : ¬ lightFromParts body ∧ luminous body := ⟨fun h => physical (naturalRule _ h),manifestation _ gift⟩

/-- ST Suppl. 85.1, ad 2 Two readings of the glass. -/
theorem light_from_a_different_cause_need_not_impose_the_opacity_attributed_to_dense_luminous_parts
    (Kind : Type)
    (glass : Kind)
    (bright transparent denseCause : Kind → Prop)
    (twoProperties : bright glass ∧ transparent glass)
    (naturalOpacity : ∀ k, denseCause k → ¬ transparent k)
    : (∃ k, bright k ∧ transparent k) ∧ ¬ denseCause glass := ⟨⟨glass,twoProperties⟩,fun h => naturalOpacity _ h twoProperties.2⟩

/-- ST Suppl. 85.1, ad 3 Colour retained and radiance added. -/
theorem a_coloured_subject_can_retain_its_colour_under_added_illumination
    (Kind : Type)
    (unlit lit : Kind)
    (colour illumination : Kind → Nat)
    (preserved : colour unlit = colour lit)
    (added : illumination unlit < illumination lit)
    : ¬ (∀ x y, colour x = colour y → illumination x = illumination y) := fun h => Nat.ne_of_lt added (h _ _ preserved)

/-- ST Suppl. 85.1, ad 4 Variation within a single body. -/
theorem a_common_positive_source_can_give_unequal_brightness_to_parts_with_different_receptivities
    (source low high : Nat)
    (positive : 0 < source)
    (dispositions : low < high)
    : source * low < source * high := Nat.mul_lt_mul_of_pos_left dispositions positive

/-- ST Suppl. 85.2, arg. 1 What does a difference of kind signify?. -/
theorem a_difference_of_source_excludes_visibility_only_if_it_makes_the_visible_quality_disproportionate_to_the_eye
    (gloriousCause suitable visible : Prop)
    (origin : gloriousCause)
    (disparity : gloriousCause → ¬ suitable)
    (seeing : visible → suitable)
    : ¬ visible := fun h => disparity origin (seeing h)

/-- ST Suppl. 85.2, arg. 2 More intense than the sun. -/
theorem the_argument_from_the_solar_disk_requires_one_injury_threshold_for_every_mode_of_radiance
    (threshold sun glory : Nat)
    (excess : threshold < sun)
    (stronger : sun < glory)
    : threshold < glory := Nat.lt_trans excess stronger

/-- ST Suppl. 85.2, arg. 3 The disciples saw Christ without seeing all his brightness. -/
theorem an_unseen_radiance_is_invisible_only_if_every_suitable_encounter_necessarily_manifests_it
    (canBeSeen seenByDisciples eyeHealthy : Prop)
    (health : eyeHealthy)
    (noManifestation : ¬ seenByDisciples)
    (necessitation : canBeSeen → eyeHealthy → seenByDisciples)
    : ¬ canBeSeen := fun h => noManifestation (necessitation h health)

/-- ST Suppl. 85.2, s. c. 1 The disciples’ sight at the Transfiguration. -/
theorem the_transfiguration_gives_a_witness_to_visibility_without_permanent_inherence
    (Kind : Type)
    (transfigured : Kind)
    (genuine permanent seenByOrdinary : Kind → Prop)
    (light : genuine transfigured)
    (anticipatory : ¬ permanent transfigured)
    (witnesses : seenByOrdinary transfigured)
    : (∃ k, genuine k ∧ seenByOrdinary k) ∧ ¬ (∀ k, genuine k → permanent k) := ⟨⟨transfigured,light,witnesses⟩,Aquinas.Tertia.a_temporary_manifestation_of_brightness_need_not_be_a_permanent_bodily_gift Kind transfigured genuine permanent light anticipatory⟩

/-- ST Suppl. 85.2, s. c. 2 Seeing the righteous at judgment. -/
theorem the_judgment_argument_requires_including_bodily_brightness_in_the_glory_seen_by_the_unjust
    (Person : Type)
    (witness : Person)
    (ordinary seesGlory seesRadiance : Person → Prop)
    (wisdom : ordinary witness ∧ seesGlory witness)
    (fullness : ∀ x, seesGlory x → seesRadiance x)
    : ∃ x, ordinary x ∧ seesRadiance x := ⟨witness,wisdom.1,fullness _ wisdom.2⟩

/-- ST Suppl. 85.2, co. The formal object of sight. -/
theorem the_same_visible_quality_can_be_the_object_of_ordinary_sight_despite_its_extraordinary_source
    (Kind : Type)
    (natural glorious : Kind)
    (visibleQuality : Kind → Nat)
    (canBeSeen : Kind → Prop)
    (commonKind : visibleQuality glorious = visibleQuality natural)
    (ordinary : canBeSeen natural)
    (kindDetermines : ∀ a b, visibleQuality a = visibleQuality b → canBeSeen a → canBeSeen b)
    : canBeSeen glorious := kindDetermines natural glorious commonKind.symm ordinary

/-- ST Suppl. 85.2, co. Why complete equivocation would empty the promise of its intended content. -/
theorem shared_words_with_disjoint_extensions_fail_to_identify_the_promised_visible_quality
    (Kind : Type)
    (animal star : Kind)
    (namedDog animalProperty : Kind → Prop)
    (nameShared : namedDog animal ∧ namedDog star)
    (difference : animalProperty animal ∧ ¬ animalProperty star)
    : ¬ (∀ x y, namedDog x → namedDog y → (animalProperty x ↔ animalProperty y)) := fun h => difference.2 ((h _ _ nameShared.1 nameShared.2).mp difference.1)

/-- ST Suppl. 85.2, ad 1 A difference in cause with sameness in species. -/
theorem different_causes_and_one_visible_kind_can_leave_the_same_natural_capacity_for_sight
    (Kind : Type)
    (natural glorious : Kind)
    (cause quality : Kind → Nat)
    (visible : Kind → Prop)
    (origins : cause natural ≠ cause glorious)
    (commonKind : quality glorious = quality natural)
    (ordinary : visible natural)
    (kindDetermines : ∀ a b, quality a = quality b → visible a → visible b)
    : cause natural ≠ cause glorious ∧ visible glorious := ⟨origins,the_same_visible_quality_can_be_the_object_of_ordinary_sight_despite_its_extraordinary_source Kind natural glorious quality visible commonKind ordinary kindDetermines⟩

/-- ST Suppl. 85.2, ad 2 Why the solar comparison does not establish injury. -/
theorem intense_intentional_reception_can_delight_an_eye_without_the_thermal_action_associated_with_injury
    (Kind : Type)
    (sun glory : Kind)
    (intensity : Kind → Nat)
    (intentional delights overheats injures : Kind → Prop)
    (stronger : intensity sun < intensity glory)
    (solarInjury : injures sun)
    (mode : intentional glory ∧ ¬ overheats glory)
    (pleasure : ∀ k, intentional k → delights k)
    (damage : ∀ k, injures k → overheats k)
    : delights glory ∧ ¬ injures glory ∧ ¬ (∀ x y, intensity x < intensity y → injures x → injures y) := ⟨pleasure _ mode.1,(fun h => mode.2 (damage _ h)),fun h => mode.2 (damage _ (h sun glory stronger solarInjury))⟩

/-- ST Suppl. 85.2, ad 3 Praepositinus on the role of will. -/
theorem one_capacity_for_radiance_can_be_manifested_in_one_encounter_and_withheld_in_another
    (Kind : Type)
    (shown withheld : Kind)
    (lightActs seen : Kind → Prop)
    (choice : lightActs shown ∧ ¬ lightActs withheld)
    (manifestation : ∀ e, seen e ↔ lightActs e)
    : seen shown ∧ ¬ seen withheld := ⟨(manifestation _).mpr choice.1,fun h => choice.2 ((manifestation _).mp h)⟩

/-- ST Suppl. 85.3, arg. 1 From radiance to necessary visibility. -/
theorem general_luminosity_entails_necessary_manifestation_only_if_it_acts_at_every_encounter
    (Kind : Type)
    (luminous : Prop)
    (reached seen : Kind → Prop)
    (radiance : luminous)
    (perpetual : ∀ e, luminous → reached e)
    (visual : ∀ e, reached e → seen e)
    : ∀ e, seen e := fun e => visual e (perpetual e radiance)

/-- ST Suppl. 85.3, arg. 2 Inferring presence from occlusion. -/
theorem obstruction_identifies_a_body_only_if_its_colour_invariably_hides_what_is_behind_it
    (Kind : Type)
    (body : Kind)
    (coloured hides detectable : Kind → Prop)
    (colour : coloured body)
    (occlusion : ∀ k, coloured k → hides k)
    (inference : ∀ k, hides k → detectable k)
    : detectable body := inference _ (occlusion _ colour)

/-- ST Suppl. 85.3, arg. 3 The comparison with fixed bodily size. -/
theorem parallel_inherence_of_size_and_colour_supports_the_objection_only_if_visibility_tracks_intrinsic_quality_alone
    (Kind : Type)
    (a b : Kind)
    (colour : Kind → Nat)
    (seen : Kind → Prop)
    (unchanged : colour a = colour b)
    (transfer : ∀ x y, colour x = colour y → (seen x ↔ seen y))
    : seen a ↔ seen b := transfer _ _ unchanged

/-- ST Suppl. 85.3, s. c. 1 Christ at Emmaus. -/
theorem the_emmaus_disappearance_supplies_an_instance_against_perpetual_public_visibility
    (Kind : Type)
    (emmaus : Kind)
    (risenEncounter seen : Kind → Prop)
    (permanentlyVisibleForAll : Prop)
    (luke : risenEncounter emmaus ∧ ¬ seen emmaus)
    (conformity : permanentlyVisibleForAll → (∀ e, risenEncounter e → seen e))
    : ¬ permanentlyVisibleForAll := fun h => luke.2 (conformity h emmaus luke.1)

/-- ST Suppl. 85.3, s. c. 2 The scope of the soul’s command. -/
theorem opposite_willed_displays_are_effective_under_complete_bodily_obedience
    (Kind : Type)
    (showing concealed : Kind)
    (willShow manifests : Kind → Prop)
    (commands : willShow showing ∧ ¬ willShow concealed)
    (obedience : ∀ e, manifests e ↔ willShow e)
    : manifests showing ∧ ¬ manifests concealed := ⟨(obedience _).mpr commands.1,fun h => commands.2 ((obedience _).mp h)⟩

/-- ST Suppl. 85.3, co. An act towards another subject with no intrinsic change. -/
theorem constant_intrinsic_colour_and_voluntary_exterior_action_can_yield_different_visual_outcomes
    (Kind : Type)
    (showing concealed : Kind)
    (colour : Kind → Nat)
    (commands acts seen : Kind → Prop)
    (quality : colour showing = colour concealed)
    (choice : commands showing ∧ ¬ commands concealed)
    (instrument : ∀ e, acts e ↔ commands e)
    (vision : ∀ e, seen e ↔ acts e)
    : colour showing = colour concealed ∧ seen showing ∧ ¬ seen concealed := ⟨quality,(vision _).mpr ((instrument _).mpr choice.1),fun h => choice.2 ((instrument _).mp ((vision _).mp h))⟩

/-- ST Suppl. 85.3, ad 1 Light under the command to show or hide. -/
theorem the_source_of_radiance_is_compatible_with_withholding_its_display_as_in_the_preceding_reply
    (Kind : Type)
    (showing concealed : Kind)
    (active seen : Kind → Prop)
    (choice : active showing ∧ ¬ active concealed)
    (manifestRule : ∀ e, seen e ↔ active e)
    : (∃ e, seen e) ∧ ¬ (∀ e, seen e) := by
  have h := one_capacity_for_radiance_can_be_manifested_in_one_encounter_and_withheld_in_another Kind showing concealed active seen choice manifestRule
  exact ⟨⟨showing,h.1⟩,fun k => h.2 (k concealed)⟩

/-- ST Suppl. 85.3, ad 2 Which colour reaches the eye?. -/
theorem two_colours_competing_for_one_full_visual_presentation_can_be_distinguished_by_withholding_the_foregrounds_action
    (Kind : Type)
    (first second : Kind)
    (front rear : Kind → Prop)
    (exclusive : ∀ e, front e → ¬ rear e)
    (display : front first)
    (background : rear second)
    : ¬ rear first ∧ ¬ front second := ⟨exclusive _ display,fun h => exclusive _ h background⟩

/-- ST Suppl. 85.3, ad 3 Quantity remains while a quality’s action is suspended. -/
theorem a_different_visibility_for_fixed_extent_does_not_imply_loss_of_an_intrinsic_visual_quality
    (Kind : Type)
    (showing concealed : Kind)
    (visible : Kind → Prop)
    (extent : Kind → Nat)
    (change : visible showing ∧ ¬ visible concealed)
    (size : extent showing = extent concealed)
    : ¬ (∀ x y, extent x = extent y → (visible x ↔ visible y)) := a_change_in_the_effect_on_the_observer_need_not_change_the_bodys_own_measure Kind showing concealed visible extent change size

end Aquinas.Supplement
