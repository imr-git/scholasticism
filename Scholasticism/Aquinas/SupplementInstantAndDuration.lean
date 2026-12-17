import Scholasticism.Aquinas.SupplementTimeAndIgnorance

namespace Aquinas.Supplement

/-- ST Suppl. 77.3. The end of time and the meaning of night (objection 1). -/
theorem abolition_of_successive_nights_after_the_end_excludes_a_later_night_without_excluding_a_boundary_configuration
    (endTime : Nat)
    (night : Nat → Prop)
    (afterEnd : ∀ t, endTime < t → ¬ night t)
    : ¬ (∃ t, endTime < t ∧ night t) := fun ⟨t,h⟩ => afterEnd t h.1 h.2

/-- ST Suppl. 77.3. The best state of time (objection 2). -/
theorem a_maximal_degree_of_illumination_is_relevant_to_the_final_state_only_if_that_state_requires_solar_illumination
    (noon finalState : Nat)
    (sunlight : Nat → Nat)
    (noonBrighter : sunlight finalState < sunlight noon)
    : sunlight noon ≠ sunlight finalState := (Nat.ne_of_gt noonBrighter)

/-- ST Suppl. 77.3. The night of Judas and the disclosure of the heart (objection 3). -/
theorem full_manifestation_of_hidden_deeds_implies_daylight_only_with_an_additional_rule_about_the_correspondence_of_event_and_time
    (E : Type)
    (finalEvent : E)
    (reveals daylit : E → Prop)
    (paul : reveals finalEvent)
    (temporalSymbol : ∀ x, reveals x → daylit x)
    : daylit finalEvent := temporalSymbol finalEvent paul

/-- ST Suppl. 77.3. Gregory’s paschal homily (contrary argument 1). -/
theorem the_night_assigned_to_christs_rising_would_determine_the_common_hour_only_if_exemplarity_preserved_that_feature
    (E : Type)
    (christ common : E)
    (nocturnal : E → Prop)
    (exemplar : E → E → Prop)
    (gregory : nocturnal christ)
    (pattern : exemplar christ common)
    (transfer : ∀ x y, exemplar x y → nocturnal x → nocturnal y)
    : nocturnal common := transfer christ common pattern gregory

/-- ST Suppl. 77.3. Luke’s thief (contrary argument 2). -/
theorem the_thief_image_determines_night_only_under_a_literal_transfer_of_the_time_of_the_comparison
    (E : Type)
    (thief advent : E)
    (isNight : E → Prop)
    (compared : E → E → Prop)
    (luke : compared advent thief)
    (thiefCase : isNight thief)
    (interpretation : ∀ x y, compared x y → isNight y → isNight x)
    : isNight advent := interpretation advent thief luke thiefCase

/-- ST Suppl. 77.3. A probable conjecture without a known hour (co.). -/
theorem a_conjecture_favouring_twilight_is_compatible_with_failure_to_know_a_unique_hour_when_more_than_one_hour_remains_open
    (E : Type)
    (twilight other : E)
    (possible favoured : E → Prop)
    (qualified : favoured twilight ∧ possible twilight)
    (openAlternative : possible other)
    (distinct : twilight ≠ other)
    : favoured twilight ∧ ¬ (∀ x y, possible x → possible y → x = y) := ⟨qualified.1,fun h => distinct (h twilight other qualified.2 openAlternative)⟩

/-- ST Suppl. 77.3. An endpoint named by a familiar configuration (reply 1). -/
theorem matching_the_last_configuration_to_an_earlier_hour_needs_no_later_interval_of_celestial_motion
    (E : Type)
    (boundary earlierHour : E)
    (configuration : E → Nat)
    (followedByMotion : E → Prop)
    (sameDisposition : configuration boundary = configuration earlierHour)
    (limit : ¬ followedByMotion boundary)
    : (∃ x, configuration x = configuration boundary) ∧ ¬ followedByMotion boundary := ⟨⟨earlierHour,sameDisposition.symm⟩,limit⟩

/-- ST Suppl. 77.3. The city illuminated in Revelation 22:5 (reply 2). -/
theorem the_city_can_be_illuminated_in_the_absence_of_solar_light_on_the_revelatory_premise_of_divine_illumination
    (E : Type)
    (city : E)
    (divineLight sunlight illuminated : E → Prop)
    (apocalypse : divineLight city ∧ ¬ sunlight city)
    (sufficiency : ∀ x, divineLight x → illuminated x)
    : illuminated city ∧ ¬ sunlight city := ⟨sufficiency city apocalypse.1,apocalypse.2⟩

/-- ST Suppl. 77.3. Different objects of manifestation and concealment (reply 3). -/
theorem two_different_fittingness_arguments_can_support_day_and_night_if_one_regards_revelation_of_deeds_and_the_other_an_unknown_date
    (E : Type)
    (day night : E)
    (fitsManifest fitsHidden : E → Prop)
    (disclosure : fitsManifest day)
    (hiddenTime : fitsHidden night)
    : (∃ x, fitsManifest x) ∧ (∃ x, fitsHidden x) := ⟨⟨day,disclosure⟩,⟨night,hiddenTime⟩⟩

/-- ST Suppl. 77.4. The order of Ezekiel 37 (objection 1). -/
theorem a_narrated_order_of_bones_flesh_and_spirit_entails_temporal_succession_only_if_the_order_of_exposition_tracks_elapsed_time
    (bones flesh spirit : Nat)
    (narrative realTime : Nat → Nat)
    (sequence : narrative bones < narrative flesh ∧ narrative flesh < narrative spirit)
    (chronological : ∀ x y, narrative x < narrative y → realTime x < realTime y)
    : realTime bones < realTime spirit := Nat.lt_trans (chronological bones flesh sequence.1) (chronological flesh spirit sequence.2)

/-- ST Suppl. 77.4. The three operations named by the objector (objection 2). -/
theorem three_operations_with_strictly_ordered_dates_occupy_more_than_one_instant
    (gather formation reunion : Nat)
    (strict : gather < formation ∧ formation < reunion)
    : gather ≠ reunion := by omega

/-- ST Suppl. 77.4. Duration of an audible sign (objection 3). -/
theorem a_signal_with_positive_duration_can_have_an_effect_at_its_end_even_if_the_effect_has_no_positive_duration
    (start stop effectTime : Nat)
    (soundInterval : start < stop)
    (terminalEffect : effectTime = stop)
    : start < effectTime ∧ effectTime = stop := by omega

/-- ST Suppl. 77.4. The local collection of material (objection 4). -/
theorem positive_time_for_a_required_local_movement_rules_out_identifying_the_whole_preparation_with_a_single_instant
    (start finish : Nat)
    (localMotion : start < finish)
    : start ≠ finish := Nat.ne_of_lt localMotion

/-- ST Suppl. 77.4. A moment in 1 Corinthians 15:51–52 (contrary argument 1). -/
theorem the_pauline_image_of_an_eyeblink_is_compatible_with_an_interval_below_a_perceptual_threshold
    (elapsed threshold : Nat)
    (quick : elapsed < threshold)
    : ¬ threshold ≤ elapsed := by omega

/-- ST Suppl. 77.4. The scope of infinite power (contrary argument 2). -/
theorem instantaneous_operation_applies_to_the_action_attributed_immediately_to_infinite_power
    (E : Type)
    (reunion : E)
    (immediateInfinite instantaneous : E → Prop)
    (damascene : immediateInfinite reunion)
    (maxim : ∀ x, immediateInfinite x → instantaneous x)
    : instantaneous reunion := maxim reunion damascene

/-- ST Suppl. 77.4. Two time scales and the terminal instant (co.). -/
theorem a_positive_but_imperceptible_preparation_can_end_at_the_same_instant_as_an_immediate_reunion
    (beginning duration threshold preparationEnd reunion : Nat)
    (work : 0 < duration ∧ duration < threshold)
    (interval : preparationEnd = beginning + duration)
    (completion : reunion = preparationEnd)
    : beginning < reunion ∧ reunion < beginning + threshold ∧ reunion = preparationEnd := by omega

/-- ST Suppl. 77.4. Ezekiel’s audience and the six days (reply 1). -/
theorem pedagogically_separate_descriptions_can_be_ordered_even_for_operations_assigned_the_same_time
    (E : Type)
    (first second : E)
    (sequence timeOf : E → Nat)
    (distinguished : sequence first < sequence second)
    (simultaneous : timeOf first = timeOf second)
    : ¬ (∀ x y, sequence x < sequence y → timeOf x < timeOf y) := by
  intro h
  have different := h first second distinguished
  omega

/-- ST Suppl. 77.4. Order by nature and conjunction at a boundary (reply 2). -/
theorem one_operation_can_end_at_the_instant_of_another_without_either_being_strictly_earlier_at_that_boundary
    (finish beginsNext : Nat)
    (joint : finish = beginsNext)
    : ¬ finish < beginsNext ∧ ¬ beginsNext < finish := by omega

/-- ST Suppl. 77.4. A sign effective at its last instant (reply 3). -/
theorem an_instrumental_sound_can_terminate_where_its_effect_occurs_without_the_effect_extending_to_the_sounds_start
    (soundStart soundEnd effectTime : Nat)
    (duration : soundStart < soundEnd)
    (terminal : effectTime = soundEnd)
    : effectTime ≠ soundStart ∧ effectTime = soundEnd := by omega

end Aquinas.Supplement
