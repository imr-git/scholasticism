import Scholasticism.Aquinas.TheFirmamentAndTheEvidenceForChoosingAReadingOfGenesis
import Scholasticism.Lombard.FirmamentAndSabbathArguments

namespace Aquinas.Prima

/-- ST I. 68.2, arg. 1 The natural place of heavy water. -/
theorem the_heaviness_of_water_excludes_its_natural_rest_above_only_given_a_single_lower_place_for_every_instance
    (Kind : Type)
    (upper : Kind)
    (water heavy restsAbove : Kind → Prop)
    (element : water upper)
    (weight : ∀ x, water x → heavy x)
    (place : ∀ x, heavy x → ¬ restsAbove x)
    : heavy upper ∧ ¬ restsAbove upper := by
  have h := weight _ element
  exact ⟨h,place _ h⟩

/-- ST I. 68.2, arg. 2 Water on a rounded support. -/
theorem the_experiment_with_flowing_water_on_a_rounded_exterior_needs_both_fluidity_and_that_exterior_shape
    (fluid roundedOutside sustained : Prop)
    (water : fluid)
    (upperFace : roundedOutside)
    (experience : fluid → roundedOutside → ¬ sustained)
    : ¬ sustained ∧ (sustained → ¬ (fluid ∧ roundedOutside)) := by
  exact ⟨experience water upperFace,fun h pair => experience pair.1 pair.2 h⟩

/-- ST I. 68.2, arg. 3 The proposed end of elemental water. -/
theorem exclusion_of_mixing_above_the_sky_excludes_useful_waters_there_only_if_mixture_is_their_only_possible_use
    (Kind : Type)
    (upper : Kind)
    (localMixture useful instituted : Kind → Prop)
    (noMix : ¬ localMixture upper)
    (oneEnd : ∀ x, useful x → localMixture x)
    (wisdom : ∀ x, instituted x → useful x)
    : ¬ useful upper ∧ ¬ instituted upper := by
  have n := fun h => noMix (oneEnd _ h)
  exact ⟨n,fun h => n (wisdom _ h)⟩

/-- ST I. 68.2, s. c. What Genesis supplies. -/
theorem the_genesis_division_gives_waters_on_both_sides_of_the_named_boundary_before_choosing_the_kind_of_heaven
    (low air stars upper : Nat)
    (order : low < air ∧ air < stars ∧ stars < upper)
    : (low < air ∧ air < upper) ∧ (low < stars ∧ stars < upper) ∧ ¬ (∀ x, low < x → x < upper → x = stars) := by
  exact Lombard.the_division_of_the_waters_requires_a_middle_boundary_but_its_identification_with_the_starry_heaven_adds_a_premise low air stars upper order

/-- ST I. 68.2, co. What is affirmed under both identifications. -/
theorem the_common_scriptural_assertion_of_waters_above_survives_the_alternative_identifications_of_the_firmament
    (Kind Person : Type)
    (firmament upper : Kind)
    (waters : Person)
    (above : Person → Kind → Prop)
    (airy starry : Kind → Prop)
    (textual : above waters firmament)
    (readings : airy firmament ∨ starry firmament)
    (comparison : above waters upper ∧ airy upper ∧ ¬ starry upper)
    : ((airy firmament ∧ above waters firmament) ∨ (starry firmament ∧ above waters firmament)) ∧ ¬ (∀ f, above waters f → starry f) := by
  have h := the_waters_above_and_the_identity_of_the_firmament Kind Person firmament waters above airy starry textual readings
  exact ⟨h,fun law => comparison.2.2 (law _ comparison.1)⟩

/-- ST I. 68.2, co. Who praises in the song?. -/
theorem the_psalmists_invitation_to_fire_and_hail_shows_why_the_invitation_to_the_waters_does_not_imply_that_they_are_intelligent
    (Kind : Type)
    (water fire observer : Kind)
    (addressed rational considers praises : Kind → Prop)
    (psalm : addressed water ∧ addressed fire)
    (inanimate : ¬ rational fire)
    (witness : rational observer ∧ considers observer)
    (contemplative : ∀ p, rational p → considers p → praises p)
    : (addressed water ∧ praises observer) ∧ ¬ (∀ x, addressed x → rational x) := by
  exact ⟨⟨psalm.1,contemplative _ witness.1 witness.2⟩,fun law => inanimate (law _ psalm.2)⟩

/-- ST I. 68.2, co. What Lombard’s alternatives leave open. -/
theorem the_scholastic_possibilities_of_solid_water_and_fine_drops_remain_distinct_from_aquinass_decision_about_superstellar_vapor
    (Kind : Type)
    (solidModel dropModel : Kind)
    (water solid drops : Kind → Prop)
    (ice : solid solidModel)
    (vapor : drops dropModel)
    (frozen : ∀ r, solid r → water r)
    (moist : ∀ r, drops r → water r)
    (alternatives : ¬ solid dropModel ∧ ¬ drops solidModel)
    : (water solidModel ∧ water dropModel) ∧ (¬ (∀ r, water r → solid r) ∧ ¬ (∀ r, water r → drops r)) ∧ solidModel ≠ dropModel := by
  have h := Lombard.affirming_upper_waters_leaves_their_mode_of_suspension_open solidModel dropModel water solid drops ice vapor frozen moist alternatives
  exact ⟨h.1,h.2,fun e => alternatives.1 (e ▸ ice)⟩

/-- ST I. 68.2, co. The waterlike and the material. -/
theorem water_as_a_name_for_transparency_and_water_as_a_name_for_bodily_matter_have_different_ranges_from_elemental_water
    (Kind : Type)
    (sphere stuff : Kind)
    (transparent material waterElement calledWater : Kind → Prop)
    (sky : transparent sphere ∧ ¬ waterElement sphere)
    (matter : material stuff)
    (byLikeness : ∀ x, transparent x → calledWater x)
    (byMaterialReading : ∀ x, material x → calledWater x)
    : (calledWater sphere ∧ ¬ waterElement sphere) ∧ calledWater stuff ∧ ¬ (∀ x, calledWater x → waterElement x) := by
  have w := byLikeness _ sky.1
  exact ⟨⟨w,sky.2⟩,byMaterialReading _ matter,fun law => sky.2 (law _ w)⟩

/-- ST I. 68.2, co. Four objections to the higher extension. -/
theorem the_perceived_behavior_of_atmospheric_water_does_not_establish_its_ascent_through_the_starry_sky
    (Kind : Type)
    (cloud : Kind)
    (ceiling summit stars : Nat)
    (level : Kind → Nat)
    (vapor : Kind → Prop)
    (sample : vapor cloud ∧ level cloud < summit)
    (position : ceiling < stars)
    (barrier : ∀ v, vapor v → level v ≤ ceiling)
    : (vapor cloud ∧ level cloud < summit) ∧ (∀ v, vapor v → level v < stars) ∧ ¬ (∃ v, vapor v ∧ stars ≤ level v) := by
  have h : ∀ v, vapor v → level v < stars := fun v hv => Nat.lt_of_le_of_lt (barrier _ hv) position
  exact ⟨sample,h,fun ⟨v,hv,far⟩ => (Nat.not_le_of_lt (h _ hv)) far⟩

/-- ST I. 68.2, co. Divisibility and physical rarefaction. -/
theorem unbounded_geometrical_subdivision_does_not_imply_unbounded_rarefaction_of_a_particular_natural_body
    (limit : Nat)
    (possibleDegree : Nat → Prop)
    (bounded : ∀ d, possibleDegree d → d ≤ limit)
    : (∀ n : Nat, ∃ m, n < m) ∧ ¬ possibleDegree (limit + 1) := by
  exact ⟨fun n => ⟨n+1,Nat.lt_succ_self n⟩,fun h => (Nat.not_succ_le_self limit) (bounded _ h)⟩

/-- ST I. 68.2, ad 1 The question about instituted natures. -/
theorem the_power_to_suspend_heavy_water_by_miracle_does_not_identify_its_natural_mode_of_support
    (Kind : Type)
    (exceptional ordinary : Kind)
    (possibleByPower naturalSupport waterPresent : Kind → Prop)
    (miracle : possibleByPower exceptional ∧ waterPresent exceptional ∧ ¬ naturalSupport exceptional)
    (nature : naturalSupport ordinary ∧ waterPresent ordinary)
    : (waterPresent ordinary ∧ naturalSupport ordinary) ∧ (waterPresent exceptional ∧ ¬ naturalSupport exceptional) ∧ ¬ (∀ r, possibleByPower r → naturalSupport r) := by
  exact ⟨⟨nature.2,nature.1⟩,⟨miracle.2.1,miracle.2.2⟩,fun law => miracle.2.2 (law _ miracle.1)⟩

/-- ST I. 68.2, ad 2 Two answers to the rounded support. -/
theorem a_concave_interior_does_not_determine_the_upper_surfaces_shape_and_solid_water_does_not_meet_the_assumption_of_fluidity
    (Kind : Type)
    (bath ice : Kind)
    (concaveInside roundedOutside solid flows : Kind → Prop)
    (vault : concaveInside bath ∧ ¬ roundedOutside bath)
    (frozen : solid ice)
    (behavior : ∀ x, solid x → ¬ flows x)
    : (¬ (∀ x, concaveInside x → roundedOutside x)) ∧ ¬ flows ice := by
  exact ⟨fun law => vault.2 (law _ vault.1),behavior _ frozen⟩

/-- ST I. 68.2, ad 3 Three accounts of their use. -/
theorem rain_continued_generation_and_cooling_belong_to_three_different_proposed_functions_of_the_upper_waters
    (Kind : Type)
    (rain rotation cooling : Kind)
    (rains generates tempers useful mixes : Kind → Prop)
    (cases : rains rain ∧ generates rotation ∧ tempers cooling)
    (functionRule : ∀ x, rains x ∨ generates x ∨ tempers x → useful x)
    (noMixture : ¬ mixes rotation)
    : (useful rain ∧ useful rotation ∧ useful cooling) ∧ ¬ (∀ x, useful x → mixes x) := by
  have r := functionRule _ (Or.inr (Or.inl cases.2.1))
  exact ⟨⟨functionRule _ (Or.inl cases.1),r,functionRule _ (Or.inr (Or.inr cases.2.2))⟩,fun law => noMixture (law _ r)⟩

/-- ST I. 68.2, ad 3 The reported sign from Saturn. -/
theorem saturns_attributed_coldness_cannot_by_itself_establish_the_proposed_cooling_water_above_the_sky
    (Kind : Type)
    (cooled other : Kind)
    (saturnCalledCold upperWaterCools : Kind → Prop)
    (first : upperWaterCools cooled)
    (effect : ∀ x, upperWaterCools x → saturnCalledCold x)
    (alternative : saturnCalledCold other ∧ ¬ upperWaterCools other)
    : (saturnCalledCold cooled ∧ saturnCalledCold other) ∧ ¬ (∀ x, saturnCalledCold x → upperWaterCools x) := by
  exact ⟨⟨effect _ first,alternative.1⟩,fun law => alternative.2 (law _ alternative.1)⟩

end Aquinas.Prima
