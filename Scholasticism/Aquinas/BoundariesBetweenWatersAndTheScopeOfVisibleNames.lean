import Scholasticism.Aquinas.TheUpperWatersTheirInterpretationAndTheLimitsOfPhysicalAnalogy

namespace Aquinas.Prima

/-- ST I. 68.3, arg. 1 One species and one natural place. -/
theorem one_natural_resting_place_for_each_species_would_give_the_two_waters_the_same_resting_place_if_their_species_are_the_same
    (Person Kind : Type)
    (upper lower : Person)
    (species naturalPlace : Person → Kind)
    (sameKind : species upper = species lower)
    (onePlace : ∀ x y, species x = species y → naturalPlace x = naturalPlace y)
    : naturalPlace upper = naturalPlace lower ∧ (naturalPlace upper ≠ naturalPlace lower → species upper ≠ species lower) := by
  exact ⟨onePlace _ _ sameKind,fun n e => n (onePlace _ _ e)⟩

/-- ST I. 68.3, arg. 2 Difference already given in species. -/
theorem different_species_would_need_no_external_agent_to_give_their_difference_if_the_difference_already_belongs_to_their_forms
    (Kind : Type)
    (upper lower : Kind)
    (naturalKind : Kind → Kind)
    (givesSpecificDifference : Prop)
    (distinct : naturalKind upper ≠ naturalKind lower)
    (criterion : givesSpecificDifference → naturalKind upper = naturalKind lower)
    : ¬ givesSpecificDifference ∧ upper ≠ lower := by
  exact ⟨fun h => distinct (criterion h),fun e => distinct (congrArg naturalKind e)⟩

/-- ST I. 68.3, arg. 3 The river wall. -/
theorem the_comparison_with_a_wall_in_a_river_requires_contact_on_both_sides_of_the_supposed_partition
    (Kind : Type)
    (riverWall sky : Kind)
    (upperContact lowerContact actsAsWall : Kind → Prop)
    (exampleWall : upperContact riverWall ∧ lowerContact riverWall)
    (gap : ¬ lowerContact sky)
    (test : ∀ x, actsAsWall x → upperContact x ∧ lowerContact x)
    : (upperContact riverWall ∧ lowerContact riverWall) ∧ ¬ actsAsWall sky ∧ riverWall ≠ sky := by
  exact ⟨exampleWall,fun h => gap (test _ h).2,fun e => gap (e ▸ exampleWall.2)⟩

/-- ST I. 68.3, s. c. A middle between two sides. -/
theorem the_command_placing_a_firmament_in_the_middle_implies_distinct_upper_and_lower_waters_under_incompatible_sides
    (Kind Person : Type)
    (firmament : Kind)
    (upper lower : Person)
    (above below : Person → Kind → Prop)
    (upperSide : above upper firmament)
    (lowerSide : below lower firmament)
    (opposed : ∀ x y, above x y → ¬ below x y)
    : (above upper firmament ∧ below lower firmament) ∧ upper ≠ lower := by
  have h := a_division_between_two_regions_of_water Kind Person firmament upper lower above below upperSide lowerSide opposed
  exact ⟨⟨upperSide,lowerSide⟩,h⟩

/-- ST I. 68.3, co. The proposed boundless ocean. -/
theorem a_reading_that_entails_infinite_water_outside_the_sky_is_disqualified_if_that_cosmology_is_demonstrably_false
    (Kind : Type)
    (genesis account : Kind)
    (proposed secured refuted admissible official impliesInfinite : Kind → Prop)
    (witness : secured genesis)
    (rule : ∀ x, proposed x → admissible x → ¬ refuted x)
    (reading : proposed account ∧ impliesInfinite account)
    (physical : ∀ x, impliesInfinite x → refuted x)
    (commitment : ∀ x, official x → admissible x)
    : secured genesis ∧ ¬ admissible account ∧ ¬ official account := by
  have h := holding_the_scriptural_witness_true_excludes_pinning_its_meaning_to_a_physical_exposition_refuted_by_certain_evidence Kind genesis account proposed secured refuted admissible official witness rule ⟨reading.1,physical _ reading.2⟩ commitment
  exact ⟨h.1.1,h.1.2,h.2⟩

/-- ST I. 68.3, co. Economy of bodily names. -/
theorem naming_earth_and_water_for_the_novice_leaves_an_unseen_bodily_medium_available_as_an_inference_from_light_and_darkness
    (Kind : Type)
    (earth water air : Kind)
    (named bodily transparent manifestsLight : Kind → Prop)
    (explicitNames : named earth ∧ named water)
    (omission : ¬ named air)
    (appearance : manifestsLight air)
    (medium : ∀ x, manifestsLight x → transparent x)
    (substrate : ∀ x, transparent x → bodily x)
    : (named earth ∧ named water) ∧ (bodily air ∧ ¬ named air) ∧ ¬ (∀ x, bodily x → named x) := by
  have h := substrate _ (medium _ appearance)
  exact ⟨explicitNames,⟨h,omission⟩,fun all => omission (all _ h)⟩

/-- ST I. 68.3, co. Two intervening regions. -/
theorem the_stellar_and_atmospheric_boundaries_can_both_divide_transparent_bodies_under_an_extended_use_of_waters
    (low cloud stars upper : Nat)
    (levels : low < cloud ∧ cloud < stars ∧ stars < upper)
    : ((low < cloud ∧ cloud < upper) ∧ (low < stars ∧ stars < upper)) ∧ cloud ≠ stars ∧ ¬ (∀ h, low < h → h < upper → h = stars) := by
  have h := Lombard.the_division_of_the_waters_requires_a_middle_boundary_but_its_identification_with_the_starry_heaven_adds_a_premise low cloud stars upper levels
  exact ⟨⟨h.1,h.2.1⟩,Nat.ne_of_lt levels.2.1,h.2.2⟩

/-- ST I. 68.3, ad 1 Generation above and rest below. -/
theorem the_place_where_rain_is_generated_can_differ_from_its_natural_place_of_rest_while_its_species_remains_the_same
    (Person Kind : Type)
    (rain pool : Person)
    (sky ground : Kind)
    (species : Person → Kind)
    (generated rests : Person → Kind)
    (kinds : species rain = species pool)
    (oneRest : ∀ x y, species x = species y → rests x = rests y)
    (places : generated rain = sky ∧ rests pool = ground)
    (separated : sky ≠ ground)
    : (rests rain = ground ∧ generated rain ≠ rests rain) ∧ species rain = species pool := by
  have h := (oneRest _ _ kinds).trans places.2
  exact ⟨⟨h,fun e => separated (places.1.symm.trans (e.trans h))⟩,kinds⟩

/-- ST I. 68.3, ad 2 A terminus and an efficient cause. -/
theorem a_common_limit_between_two_kinds_need_not_be_what_makes_their_species_different
    (Kind : Type)
    (upper lower : Kind)
    (species : Kind → Kind)
    (boundedBySky : Kind → Prop)
    (causesNewDifference : Prop)
    (sides : boundedBySky upper ∧ boundedBySky lower)
    (kinds : species upper ≠ species lower)
    (test : causesNewDifference → species upper = species lower)
    : (boundedBySky upper ∧ boundedBySky lower) ∧ ¬ causesNewDifference := by
  exact ⟨sides,fun h => kinds (test h)⟩

/-- ST I. 68.3, ad 3 The lower point of contact. -/
theorem the_lower_boundary_can_touch_a_body_called_water_even_when_it_does_not_touch_elemental_water
    (Kind : Type)
    (air upper : Kind)
    (transparent calledWater elemental touches : Kind → Prop)
    (adjoining : touches air ∧ touches upper)
    (medium : transparent air ∧ transparent upper)
    (useOfName : ∀ x, transparent x → calledWater x)
    (airKind : ¬ elemental air)
    : ((touches air ∧ calledWater air) ∧ (touches upper ∧ calledWater upper)) ∧ ¬ (∀ x, touches x → calledWater x → elemental x) := by
  have h := useOfName _ medium.1
  exact ⟨⟨⟨adjoining.1,h⟩,⟨adjoining.2,useOfName _ medium.2⟩⟩,fun law => airKind (law _ adjoining.1 h)⟩

end Aquinas.Prima
