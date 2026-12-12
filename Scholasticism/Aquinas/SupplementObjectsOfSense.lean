import Scholasticism.Aquinas.SupplementImmunityAndPerception

namespace Aquinas.Supplement

/-- ST Suppl. 82.4, arg. 1 Touch and external predominance. -/
theorem touch_would_be_excluded_only_if_every_act_of_touch_required_a_material_change
    (Kind : Type)
    (touch : Kind)
    (active materialChange : Kind → Prop)
    (necessity : active touch → materialChange touch)
    (immune : ¬ materialChange touch)
    : ¬ (∀ k, active k) := fun h => immune (necessity (h touch))

/-- ST Suppl. 82.4, arg. 2 Is feeding the only use of taste?. -/
theorem the_cessation_of_ordinary_nutrition_would_make_taste_purposeless_only_if_nutrition_exhausted_its_uses
    (Kind : Type)
    (feeding sleep generation : Kind)
    (firstOnly reachesLast ordinary : Kind → Prop)
    (usefulTaste : Prop)
    (roles : firstOnly feeding ∧ firstOnly sleep ∧ firstOnly generation)
    (ends : ∀ k, firstOnly k → ¬ reachesLast k)
    (ordering : ∀ k, ordinary k → reachesLast k)
    (soleEnd : usefulTaste → ordinary feeding)
    : ¬ usefulTaste := by
  have h := an_operation_solely_ordered_to_acquiring_or_maintaining_bodily_integrity_is_outside_the_articles_final_mode_of_life Kind feeding sleep generation firstOnly reachesLast ordinary roles ends ordering
  exact fun t => h.1 (soleEnd t)

/-- ST Suppl. 82.4, arg. 3 Smell and evaporation. -/
theorem incorruption_would_exclude_every_act_of_smelling_if_smell_always_required_a_decomposing_exhalation
    (Kind : Type)
    (smells vapour dissolution : Kind → Prop)
    (mechanism : ∀ e, smells e → vapour e)
    (decay : ∀ e, vapour e → dissolution e)
    (renewal : ∀ e, ¬ dissolution e)
    : ∀ e, ¬ smells e := fun e h => renewal _ (decay _ (mechanism _ h))

/-- ST Suppl. 82.4, arg. 4 Is instruction the only end of hearing?. -/
theorem the_absence_of_learning_excludes_hearing_only_if_every_hearing_serves_new_instruction
    (Kind : Type)
    (hearing learning : Kind → Prop)
    (exclusiveEnd : ∀ e, hearing e → learning e)
    (wisdom : ∀ e, ¬ learning e)
    : ¬ (∃ e, hearing e) := fun ⟨e,h⟩ => wisdom e (exclusiveEnd e h)

/-- ST Suppl. 82.4, arg. 5 The illuminated mirror and the pupil. -/
theorem a_luminous_pupil_could_not_see_if_luminosity_excluded_reception_of_visible_form
    (Kind : Type)
    (pupil : Kind)
    (luminous receives sees : Kind → Prop)
    (glory : luminous pupil)
    (mirrorRule : ∀ k, luminous k → ¬ receives k)
    (sight : ∀ k, sees k → receives k)
    : ¬ sees pupil := fun h => mirrorRule _ glory (sight _ h)

/-- ST Suppl. 82.4, arg. 6 The proposed bound from the visual angle. -/
theorem a_fixed_minimum_visible_angle_can_impose_a_finite_range_without_fixing_the_same_range_for_all_eyes
    (angle oldThreshold betterThreshold : Nat)
    (geometry : betterThreshold ≤ angle ∧ angle < oldThreshold)
    : ¬ oldThreshold ≤ angle ∧ betterThreshold ≤ angle := ⟨Nat.not_le_of_lt geometry.2,geometry.1⟩

/-- ST Suppl. 82.4, s. c. 1 Potency joined to act. -/
theorem a_maximal_perfection_rule_selects_an_active_faculty_if_each_dormant_faculty_has_a_strictly_better_attainable_condition
    (Kind : Type)
    (faculty : Kind)
    (dormant betterPossible : Kind → Prop)
    (improvement : ∀ k, dormant k → betterPossible k)
    (perfection : ¬ betterPossible faculty)
    : ¬ dormant faculty := fun h => perfection (improvement _ h)

/-- ST Suppl. 82.4, s. c. 2 The just and the wicked as subjects of experience. -/
theorem the_argument_from_bodily_recompense_to_sensory_experience_requires_participation_at_the_power_nearer_the_soul
    (Kind : Type)
    (body faculty : Kind)
    (receivesRecompense hasExperience : Kind → Prop)
    (nearer : Kind → Kind → Prop)
    (bodily : receivesRecompense body)
    (closeness : nearer faculty body)
    (transfer : ∀ f b, nearer f b → receivesRecompense b → receivesRecompense f)
    (experience : receivesRecompense faculty → hasExperience faculty)
    : hasExperience faculty := experience (transfer _ _ closeness bodily)

/-- The five sense powers distinguished in Supplement 82.4. -/
inductive RestoredSense where
  | seeing | touching | hearing | smelling | tasting
  deriving DecidableEq

/-- The accepted account treats tasting an associated moisture as a possibility. -/
def objectAvailableToSense (moisture : Bool) : RestoredSense → Bool
  | .tasting => moisture
  | .seeing | .touching | .hearing | .smelling => true

/-- ST Suppl. 82.4, co. Why the proposed absence of media is insufficient. -/
theorem a_shared_medium_cannot_be_absent_for_hearing_and_smell_if_it_is_present_for_sight
    (Kind : Type)
    (sight hearing smell : Kind)
    (medium : Kind → Nat)
    (available : Nat → Prop)
    (shared : medium hearing = medium sight ∧ medium smell = medium sight)
    (air : available (medium sight))
    : available (medium hearing) ∧ available (medium smell) := ⟨shared.1.symm ▸ air,shared.2.symm ▸ air⟩

/-- ST Suppl. 82.4, co. Objects of smell and hearing. -/
theorem fragrance_and_vocal_praise_provide_objects_for_two_senses_omitted_by_the_first_opinion
    (fragrance praise air olfactory auditory smells hears : Prop)
    (objects : fragrance ∧ praise)
    (present : air ∧ olfactory ∧ auditory)
    (scent : fragrance → air → olfactory → smells)
    (sound : praise → air → auditory → hears)
    : smells ∧ hears := ⟨scent objects.1 present.1 present.2.1,sound objects.2 present.1 present.2.2⟩

/-- ST Suppl. 82.4, co. Scent, praise and the possible object of taste. -/
theorem the_four_unconditional_senses_and_the_conditional_taste_exhaust_the_five_cases
    (k : RestoredSense)
    (moisture : Bool)
    : objectAvailableToSense moisture k = true ↔ k ≠ .tasting ∨ moisture = true := by cases k <;> simp [objectAvailableToSense]

/-- ST Suppl. 82.4, ad 1 Tangibility and the example of Adam. -/
theorem an_object_can_be_felt_without_material_damage_just_as_an_object_can_be_seen_without_materially_recolouring_the_pupil
    (Kind : Type)
    (object organ : Kind)
    (hot : Kind → Prop)
    (receives feels : Kind → Kind → Prop)
    (quality : hot object)
    (reception : receives organ object ∧ ¬ hot organ)
    (touch : ∀ r s, receives r s → hot s → feels r s)
    : feels organ object ∧ ¬ hot organ := by
  have perception := reception_of_an_external_sensible_quality_can_yield_perception_without_the_organ_acquiring_that_quality Kind object organ hot receives feels quality reception touch
  exact ⟨perception.1,perception.2.1⟩

/-- ST Suppl. 82.4, ad 2 Taste as judge of flavours. -/
theorem the_status_of_taste_in_the_five_sense_division_depends_precisely_on_the_proposed_moisture
    (moisture : Bool)
    : objectAvailableToSense moisture .tasting = true ↔ moisture = true := by simpa using the_four_unconditional_senses_and_the_conditional_taste_exhaust_the_five_cases RestoredSense.tasting moisture

/-- ST Suppl. 82.4, ad 3 Odour at a distance in the proposed physiology. -/
theorem a_vapour_only_explanation_fails_within_the_authors_proposed_finite_distribution_bound
    (available required : Nat)
    (reachesByVapour : Prop)
    (insufficient : available < required)
    (budget : reachesByVapour → required ≤ available)
    : ¬ reachesByVapour := fun h => Nat.not_le_of_lt insufficient (budget h)

/-- ST Suppl. 82.4, ad 4 Hearing praise. -/
theorem vocal_praise_supplies_an_end_for_hearing_without_any_new_lesson
    (Kind : Type)
    (praise : Kind)
    (audible heard learns : Kind → Prop)
    (praising : audible praise ∧ ¬ learns praise)
    (reception : ∀ e, audible e → heard e)
    : (∃ e, heard e ∧ ¬ learns e) ∧ ¬ (∀ e, heard e → learns e) := ⟨⟨praise,reception _ praising.1,praising.2⟩,fun h => praising.2 (h _ (reception _ praising.1))⟩

/-- ST Suppl. 82.4, ad 5 Reception and reflection in the mirror. -/
theorem failure_of_a_reflected_image_does_not_show_that_the_medium_failed_to_receive_light
    (Kind : Type)
    (medium : Kind)
    (receives reflects showsImage : Kind → Prop)
    (illumination : receives medium ∧ ¬ reflects medium)
    (display : ∀ m, showsImage m → reflects m)
    : receives medium ∧ ¬ showsImage medium := ⟨illumination.1,fun h => illumination.2 (display _ h)⟩

/-- ST Suppl. 82.4, ad 6 A lower sensory threshold enlarges the detectable range. -/
theorem lowering_the_threshold_preserves_all_previously_visible_angles_and_can_admit_a_strictly_smaller_one
    (lower ordinary : Nat)
    (sensitive : lower < ordinary)
    (positive : 0 < lower)
    : (∀ angle, ordinary ≤ angle → lower ≤ angle) ∧ (∃ angle, 0 < angle ∧ lower ≤ angle ∧ ¬ ordinary ≤ angle) := ⟨fun _ h => Nat.le_trans (Nat.le_of_lt sensitive) h,⟨lower,positive,Nat.le_refl _,Nat.not_le_of_lt sensitive⟩⟩

end Aquinas.Supplement
