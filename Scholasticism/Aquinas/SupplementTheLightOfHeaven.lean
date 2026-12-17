import Scholasticism.Aquinas.SupplementCessationOfCelestialMotion

namespace Aquinas.Supplement

/-- ST Suppl. 91.3, arg. 1 The reach of cleansing fire. -/
theorem a_purifying_fire_that_does_not_reach_heaven_excludes_heavenly_renewal_only_if_reaching_it_is_necessary
    (Kind : Type)
    (heaven : Kind)
    (reached brightened : Kind → Prop)
    (range : ¬ reached heaven)
    (necessary : ∀ k, brightened k → reached k)
    : ¬ brightened heaven := fun h => range (necessary _ h)

/-- ST Suppl. 91.3, arg. 2 Motion and light as causes of generation. -/
theorem the_loss_of_a_common_effect_ends_two_causes_only_if_each_depends_on_continuing_to_produce_it
    (generation motion light : Prop)
    (endOfGeneration : ¬ generation)
    (soleMotionOffice : motion → generation)
    (soleLightOffice : light → generation)
    : ¬ motion ∧ ¬ light := ⟨fun h => endOfGeneration (soleMotionOffice h),fun h => endOfGeneration (soleLightOffice h)⟩

/-- ST Suppl. 91.3, arg. 3 Invariance and the Fall. -/
theorem an_invariance_objection_to_future_improvement_needs_a_symmetry_with_the_past_fall
    (gains declined substantialChange : Prop)
    (parallel : gains → declined)
    (deterioration : declined → substantialChange)
    (stable : ¬ substantialChange)
    : ¬ gains := fun h => stable (deterioration (parallel h))

/-- ST Suppl. 91.3, arg. 4 Genesis and the moon’s original office. -/
theorem restoring_a_lost_equality_of_solar_and_lunar_brightness_would_make_the_original_moon_a_daylight_source
    (moonBefore sunNow daylightThreshold : Nat)
    (restoresLost : Prop)
    (restoration : restoresLost → moonBefore = sunNow)
    (daylight : daylightThreshold ≤ sunNow)
    (night : moonBefore < daylightThreshold)
    : ¬ restoresLost := fun h => (Nat.not_le_of_lt night) (restoration h ▸ daylight)

/-- ST Suppl. 91.3, arg. 5 The city has no need of sun or moon. -/
theorem freedom_from_needing_the_sun_rules_out_its_increase_only_if_every_human_use_is_a_need
    (enhanced used needed : Prop)
    (apocalypse : ¬ needed)
    (purpose : enhanced → used)
    (restriction : used → needed)
    : ¬ enhanced := fun h => apocalypse (restriction (purpose h))

/-- ST Suppl. 91.3, arg. 6 Maimonides on the proportion of means to end. -/
theorem a_size_based_rule_about_instruments_excludes_a_small_beneficiary_only_on_that_measure_of_worth
    (sky human : Nat)
    (serves : Prop)
    (magnitude : human < sky)
    (proportion : serves → sky ≤ human)
    : ¬ serves := fun h => (Nat.not_le_of_lt magnitude) (proportion h)

/-- ST Suppl. 91.3, s. c. 1 The numerical comparison in Isaiah. -/
theorem the_literal_sevenfold_solar_measure_in_isaiah_exceeds_any_positive_present_brightness
    (present futureLight : Nat)
    (positive : 0 < present)
    (reading : futureLight = 7 * present)
    : present < futureLight := by omega

/-- ST Suppl. 91.3, s. c. 2 The nobler part of the world. -/
theorem improvement_of_heaven_requires_brightness_if_no_other_remaining_feature_can_supply_its_improvement
    (Kind : Type)
    (heaven : Kind)
    (renewed improves brighter : Kind → Prop)
    (renewal : renewed heaven)
    (noblerPart : ∀ k, renewed k → improves k)
    (remainingMode : improves heaven → brighter heaven)
    : brighter heaven := remainingMode (noblerPart _ renewal)

/-- ST Suppl. 91.3, s. c. 3 The expectation of glory. -/
theorem the_expectation_in_romans_applies_to_celestial_brightness_through_the_glosss_two_identifications
    (Kind : Type)
    (sky : Kind)
    (groans awaits benefits brighter : Kind → Prop)
    (gloss : groans sky)
    (paul : ∀ k, groans k → awaits k)
    (purpose : ∀ k, awaits k → benefits k)
    (adornment : benefits sky → brighter sky)
    : brighter sky := adornment (purpose _ (paul _ gloss))

/-- ST Suppl. 91.3, co. Wisdom 13 and Sirach 43. -/
theorem wisdom_manifested_in_created_beauty_selects_brightness_as_the_heavenly_feature_to_be_enhanced
    (Kind : Type)
    (brightness : Kind)
    (displaysBeauty signOfWisdom enhanced : Kind → Prop)
    (sirach : displaysBeauty brightness)
    (wisdom : ∀ k, displaysBeauty k → signOfWisdom k)
    (renewal : ∀ k, signOfWisdom k → enhanced k)
    : enhanced brightness := renewal _ (wisdom _ sirach)

/-- ST Suppl. 91.3, ad 1 Preparation and efficient cause. -/
theorem a_pure_subject_can_receive_a_divine_gift_without_undergoing_the_preparatory_cleansing_of_impurity
    (Kind : Type)
    (heaven : Kind)
    (impure needsCleansing receivesGift : Kind → Prop)
    (pure : ¬ impure heaven)
    (task : ∀ k, needsCleansing k → impure k)
    (gift : receivesGift heaven)
    : receivesGift heaven ∧ ¬ needsCleansing heaven := ⟨gift,fun h => pure (task _ h)⟩

/-- ST Suppl. 91.3, ad 2 Two causal contributions with different grounds of retention. -/
theorem a_perfection_belonging_to_the_shining_body_can_remain_when_a_motion_ordered_to_generation_ceases
    (Kind : Type)
    (light motion : Kind)
    (intrinsic remains : Kind → Prop)
    (generates : Prop)
    (radiance : intrinsic light)
    (preserved : ∀ k, intrinsic k → remains k)
    (office : remains motion → generates)
    (endOfOffice : ¬ generates)
    : remains light ∧ ¬ remains motion := ⟨preserved _ radiance,fun h => endOfOffice (office h)⟩

/-- ST Suppl. 91.3, ad 3 The Fall and glorification compared. -/
theorem a_decline_in_human_benefit_can_leave_intrinsic_light_intact_while_a_later_supernatural_increase_is_real

    : ∃ before after future benefitBefore benefitAfter : Nat, before = after ∧ after < future ∧ benefitAfter < benefitBefore := ⟨1,1,2,1,0,rfl,by decide,by decide⟩

/-- ST Suppl. 91.3, ad 4 Benefit and the numerical comparisons. -/
theorem equal_benefit_from_lunar_and_solar_light_does_not_imply_equal_intrinsic_brightness

    : ∃ moon sun moonBenefit sunBenefit : Nat, moon < sun ∧ moonBenefit = sunBenefit := ⟨1,2,1,1,by decide,rfl⟩

/-- ST Suppl. 91.3, ad 5 Necessity and fuller perfection. -/
theorem seeing_a_created_sign_can_be_a_use_even_when_the_intellect_has_no_need_of_it_for_vision_of_the_essence
    (Kind : Type)
    (intellect eye : Kind)
    (seesEssence seesSign requiresSign : Kind → Prop)
    (intellectual : seesEssence intellect ∧ ¬ requiresSign intellect)
    (sensible : ¬ seesEssence eye ∧ seesSign eye)
    : (∃ k, seesSign k ∧ ¬ seesEssence k) ∧ ¬ requiresSign intellect := (the_loss_of_nutritive_need_and_direct_intellectual_vision_leave_a_distinct_bodily_role_for_created_signs _ _ _ _ _ _ intellectual sensible).2

/-- ST Suppl. 91.3, ad 6 Maimonides and the order of ends. -/
theorem a_size_ranking_cannot_settle_an_order_of_ends_when_the_rational_principle_has_a_different_ranking
    (Kind : Type)
    (sky human : Kind)
    (size excellence : Kind → Nat)
    (physical : size human < size sky)
    (rational : excellence sky < excellence human)
    : ¬ (∀ x y, size x < size y → excellence x < excellence y) := fun h => (Nat.lt_asymm rational) (h _ _ physical)

end Aquinas.Supplement
