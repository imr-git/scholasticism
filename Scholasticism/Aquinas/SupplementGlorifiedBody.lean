import Scholasticism.Aquinas.SupplementResurrection

namespace Aquinas.Supplement

/-- ST Suppl. 80.1. Operations and organic integrity. -/
theorem restoration_of_integrity_extends_to_the_parts_needed_for_operations
    (E : Type)
    (organ : E)
    (neededForOperation belongsToIntegrity restored : E → Prop)
    (office : neededForOperation organ)
    (organization : ∀ x, neededForOperation x → belongsToIntegrity x)
    (perfection : ∀ x, belongsToIntegrity x → restored x)
    : restored organ := perfection organ (organization organ office)

/-- ST Suppl. 80.2. Secondary perfections of the body. -/
theorem a_secondary_perfection_can_contribute_to_the_restored_whole
    (E : Type)
    (hair : E)
    (contributesProtection secondaryPerfection restored : E → Prop)
    (service : contributesProtection hair)
    (adornment : ∀ x, contributesProtection x → secondaryPerfection x)
    (completion : ∀ x, secondaryPerfection x → restored x)
    : restored hair := completion hair (adornment hair service)

/-- ST Suppl. 80.3. Bodily fluids and incorporation. -/
theorem incorporation_into_a_member_distinguishes_one_class_of_bodily_fluid
    (E : Type)
    (tissue waste : E)
    (incorporated discarded countsTowardIntegrity : E → Prop)
    (assimilation : incorporated tissue)
    (elimination : discarded waste)
    (membership : ∀ x, incorporated x → countsTowardIntegrity x)
    (exclusion : ∀ x, discarded x → ¬ countsTowardIntegrity x)
    : countsTowardIntegrity tissue ∧ ¬ countsTowardIntegrity waste := ⟨membership tissue assimilation, exclusion waste elimination⟩

/-- ST Suppl. 80.4. What belongs to the truth of human nature. -/
theorem participation_in_human_form_and_material_origin_are_distinct_considerations
    (E : Type)
    (newlyAssimilated : E)
    (participatesInForm truePart fromFood : E → Prop)
    (assimilation : participatesInForm newlyAssimilated)
    (nutrition : fromFood newlyAssimilated)
    (truthOfNature : ∀ x, participatesInForm x → truePart x)
    : truePart newlyAssimilated ∧ fromFood newlyAssimilated := ⟨truthOfNature newlyAssimilated assimilation, nutrition⟩

/-- ST Suppl. 80.5. Material turnover and quantity. -/
theorem the_sum_of_all_material_ever_assimilated_can_exceed_a_suitable_body
    (historicalTotal matureMeasure : Nat)
    (turnover : matureMeasure < historicalTotal)
    : historicalTotal ≠ matureMeasure := fun h => Nat.lt_irrefl matureMeasure (h ▸ turnover)

/-- ST Suppl. 81.1. The age of completed growth. -/
theorem the_source_places_restored_maturity_at_the_terminus_of_growth
    (E : Type)
    (childhood maturity senescence : E)
    (completeGrowth freeOfDecline : E → Prop)
    (growing : ¬ completeGrowth childhood)
    (peak : completeGrowth maturity ∧ freeOfDecline maturity)
    (advanced : ¬ freeOfDecline senescence)
    : (completeGrowth maturity ∧ freeOfDecline maturity) ∧ ¬ (completeGrowth childhood ∧ freeOfDecline childhood) ∧ ¬ (completeGrowth senescence ∧ freeOfDecline senescence) := ⟨peak, fun h => growing h.1, fun h => advanced h.2⟩

/-- ST Suppl. 81.2. Stature and individual nature. -/
theorem individual_measures_can_differ_under_one_rule_of_restoration
    (E : Type)
    (first second : E)
    (matureHeight restoredHeight : E → Nat)
    (variation : matureHeight first ≠ matureHeight second)
    (rule : ∀ x, restoredHeight x = matureHeight x)
    : restoredHeight first ≠ restoredHeight second := fun h => variation ((rule first).symm.trans (h.trans (rule second)))

/-- ST Suppl. 81.3. Sex difference and bodily integrity. -/
theorem restoring_individual_sex_differences_does_not_entail_disordered_desire
    (E F : Type)
    (first second : E)
    (sexOf : E → F)
    (shameFromDesire : E → Prop)
    (difference : sexOf first ≠ sexOf second)
    (glory : ∀ x, ¬ shameFromDesire x)
    : sexOf first ≠ sexOf second ∧ ¬ shameFromDesire first ∧ ¬ shameFromDesire second := ⟨difference, glory first, glory second⟩

/-- ST Suppl. 81.4. Life sustained without ordinary maintenance. -/
theorem removing_a_maintenance_end_removes_the_need_for_its_operations
    (E : Type)
    (nutrition : E)
    (neededForGlorifiedLife presupposesLoss actualLoss : E → Prop)
    (function : presupposesLoss nutrition)
    (rule : ∀ x, neededForGlorifiedLife x → presupposesLoss x → actualLoss x)
    (permanence : ¬ actualLoss nutrition)
    : ¬ neededForGlorifiedLife nutrition := fun h => permanence (rule nutrition h function)

/-- ST Suppl. 82.1. Impassibility as exclusion of harmful change. -/
theorem complete_subordination_to_the_soul_excludes_harmful_change
    (E : Type)
    (body : E)
    (governedByGlorifiedSoul changeAgainstDisposition harmfulPassion : E → Prop)
    (glory : governedByGlorifiedSoul body)
    (governance : ∀ x, governedByGlorifiedSoul x → ¬ changeAgainstDisposition x)
    (harm : ∀ x, harmfulPassion x → changeAgainstDisposition x)
    : ¬ harmfulPassion body := fun h => governance body glory (harm body h)

/-- ST Suppl. 82.2. Varying causes of a shared immunity. -/
theorem degrees_in_a_cause_need_not_be_degrees_in_the_absence_of_suffering
    (E : Type)
    (first second : E)
    (dominion : E → Nat)
    (impassible : E → Prop)
    (difference : dominion first < dominion second)
    (immunity : ∀ x, impassible x)
    : dominion first < dominion second ∧ impassible first ∧ impassible second := ⟨difference, immunity first, immunity second⟩

/-- ST Suppl. 82.3. How an impassible body can sense. -/
theorem intentional_reception_in_sense_can_occur_without_material_alteration
    (E : Type)
    (perception : E)
    (sensibleFormReceived materialChange actualSense : E → Prop)
    (form : sensibleFormReceived perception)
    (undamaged : ¬ materialChange perception)
    (act : ∀ x, sensibleFormReceived x → actualSense x)
    : actualSense perception ∧ ¬ materialChange perception := ⟨act perception form, undamaged⟩

/-- ST Suppl. 82.4. Sense powers and the availability of objects. -/
theorem a_sense_power_can_be_present_without_its_accustomed_food_object
    (E : Type)
    (taste : E)
    (sensePower actsOnFood ingestsFood : E → Prop)
    (integrity : sensePower taste)
    (objectRule : ∀ x, actsOnFood x → ingestsFood x)
    (noNutrition : ¬ ingestsFood taste)
    : sensePower taste ∧ ¬ actsOnFood taste := ⟨integrity, fun h => noNutrition (objectRule taste h)⟩

/-- ST Suppl. 83.1. Subtlety and spiritual power. -/
theorem spiritual_governance_need_not_convert_a_body_into_a_spirit
    (E : Type)
    (body : E)
    (obedientToSpirit subtle remainsBody : E → Prop)
    (governance : obedientToSpirit body)
    (spiritualization : ∀ x, obedientToSpirit x → subtle x)
    (identity : remainsBody body)
    : subtle body ∧ remainsBody body := ⟨spiritualization body governance, identity⟩

/-- ST Suppl. 83.2. Subtlety and the closed doors. -/
theorem a_miraculous_colocation_need_not_be_a_property_of_glorification
    (E : Type)
    (body : E)
    (divinelyEnabled naturalToSubtlety colocated : E → Prop)
    (miracle : divinelyEnabled body)
    (action : ∀ x, divinelyEnabled x → colocated x)
    (limit : ¬ naturalToSubtlety body)
    : colocated body ∧ ¬ naturalToSubtlety body := ⟨action body miracle, limit⟩

/-- ST Suppl. 83.3. Place and numerical distinction. -/
theorem distinct_subsistence_can_be_preserved_with_shared_location
    (E F : Type)
    (first second : E)
    (placeOf : E → F)
    (distinction : first ≠ second)
    (miracle : placeOf first = placeOf second)
    : ¬ (∀ x y, placeOf x = placeOf y → x = y) := fun h => distinction (h first second miracle)

/-- ST Suppl. 83.4. Possibility and the order actually maintained. -/
theorem a_possible_effect_need_not_be_realized_between_two_glorified_bodies
    (E : Type)
    (twoBlessed : E)
    (possibleTogether sharesPlace orderedDistinct : E → Prop)
    (possibility : possibleTogether twoBlessed)
    (fittingOrder : orderedDistinct twoBlessed)
    (preservation : ∀ x, orderedDistinct x → ¬ sharesPlace x)
    : possibleTogether twoBlessed ∧ ¬ sharesPlace twoBlessed := ⟨possibility, preservation twoBlessed fittingOrder⟩

/-- ST Suppl. 83.5. The dimensional measure of place. -/
theorem an_equal_dimensional_measure_excludes_a_smaller_occupied_place
    (bodySize placeSize : Nat)
    (properDimensions : placeSize = bodySize)
    : ¬ placeSize < bodySize := fun h => Nat.lt_irrefl bodySize (properDimensions ▸ h)

/-- ST Suppl. 83.6. What palpability adds to tangibility. -/
theorem tangibility_does_not_entail_palpable_resistance
    (E : Type)
    (air : E)
    (affectsTouch resists palpable : E → Prop)
    (tangible : affectsTouch air)
    (divides : ¬ resists air)
    (criterion : ∀ x, palpable x → resists x)
    : affectsTouch air ∧ ¬ palpable air := ⟨tangible, fun h => divides (criterion air h)⟩

/-- ST Suppl. 84.1. Agility as a positive bodily disposition. -/
theorem mobility_under_the_will_is_a_further_effect_of_subordination
    (E : Type)
    (body : E)
    (fullyObedient respondsToWill agile : E → Prop)
    (subjection : fullyObedient body)
    (motion : ∀ x, fullyObedient x → respondsToWill x)
    (propertyRule : ∀ x, respondsToWill x → agile x)
    : agile body := propertyRule body (motion body subjection)

/-- ST Suppl. 84.2. Movement without loss of beatitude. -/
theorem a_change_of_location_need_not_interrupt_the_vision_of_god
    (E F : Type)
    (saint : E)
    (fromPlace toPlace : F)
    (enjoysVisionAt : E → F → Prop)
    (travel : fromPlace ≠ toPlace)
    (vision : ∀ place, enjoysVisionAt saint place)
    : fromPlace ≠ toPlace ∧ enjoysVisionAt saint fromPlace ∧ enjoysVisionAt saint toPlace := ⟨travel, vision fromPlace, vision toPlace⟩

/-- ST Suppl. 84.3. The temporal extent of local motion. -/
theorem very_rapid_motion_does_not_identify_its_two_temporal_bounds
    (E : Type)
    (beginning ending : E)
    (precedes : E → E → Prop)
    (interval : precedes beginning ending)
    (irreflexive : ∀ t, ¬ precedes t t)
    : beginning ≠ ending := fun h => irreflexive ending (h ▸ interval)

/-- ST Suppl. 85.1. Clarity as the communication of glory. -/
theorem bodily_brightness_functions_as_a_sign_of_the_souls_glory
    (E : Type)
    (soul body : E)
    (glorifies : E → E → Prop)
    (luminous disclosesGlory : E → Prop)
    (overflow : glorifies soul body)
    (brightness : ∀ x y, glorifies x y → luminous y)
    (signification : ∀ y, luminous y → disclosesGlory y)
    : disclosesGlory body := signification body (brightness soul body overflow)

/-- ST Suppl. 85.2. Visibility to an unglorified eye. -/
theorem ordinary_sight_can_receive_a_luminosity_of_the_same_sensible_kind
    (E : Type)
    (brightness : E)
    (visibleKind exceedsNaturalVision visibleToOrdinarySight : E → Prop)
    (nature : visibleKind brightness)
    (measure : ¬ exceedsNaturalVision brightness)
    (optics : ∀ x, visibleKind x → ¬ exceedsNaturalVision x → visibleToOrdinarySight x)
    : visibleToOrdinarySight brightness := optics brightness nature measure

/-- ST Suppl. 85.3. Visibility under the governance of the soul. -/
theorem the_power_to_withhold_an_effect_differs_from_invisibility_by_nature
    (E : Type)
    (body : E)
    (capableOfVisibility manifestsToEye visibleHere : E → Prop)
    (aptitude : capableOfVisibility body)
    (withheld : ¬ manifestsToEye body)
    (condition : ∀ x, visibleHere x → manifestsToEye x)
    : capableOfVisibility body ∧ ¬ visibleHere body := ⟨aptitude, fun h => withheld (condition body h)⟩

/-- ST Suppl. 86.1. Bodily integrity in the source’s account of the damned. -/
theorem restoration_of_integrity_need_not_confer_the_gifts_of_glory
    (E : Type)
    (body : E)
    (integral glorified passible : E → Prop)
    (restoration : integral body)
    (noGlory : ¬ glorified body)
    (nature : ∀ x, integral x → ¬ glorified x → passible x)
    : integral body ∧ passible body := ⟨restoration, nature body restoration noGlory⟩

/-- ST Suppl. 86.2. Two routes to incorruptibility. -/
theorem incorruptibility_can_result_from_the_absence_of_a_moving_cause
    (E : Type)
    (body : E)
    (activeCause corrupts retainsNaturalSusceptibility : E → Prop)
    (absence : ¬ activeCause body)
    (causality : ∀ x, corrupts x → activeCause x)
    (naturalBasis : retainsNaturalSusceptibility body)
    : ¬ corrupts body ∧ retainsNaturalSusceptibility body := ⟨fun h => absence (causality body h), naturalBasis⟩

/-- ST Suppl. 86.3. Affliction without corruption. -/
theorem suffering_is_distinct_from_being_destroyed
    (E : Type)
    (body : E)
    (suffers destroyed : E → Prop)
    (affliction : suffers body)
    (preservation : ¬ destroyed body)
    : ¬ (∀ x, suffers x → destroyed x) := fun h => preservation (h body affliction)

end Aquinas.Supplement
