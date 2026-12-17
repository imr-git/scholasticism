import Scholasticism.Aquinas.SupplementExpressAndInterpretativePrayer

namespace Aquinas.Supplement

/-- ST Suppl. 73.1. Peace and security in 1 Thessalonians 5:3 (objection 1). -/
theorem the_existence_of_a_sign_does_not_preclude_some_people_feeling_secure_if_they_disregard_it
    (E : Type)
    (secure fearful : E)
    (aware alarmed : E → Prop)
    (responses : (aware secure ∧ ¬ alarmed secure) ∧ (aware fearful ∧ alarmed fearful))
    : (∃ p, aware p ∧ ¬ alarmed p) ∧ (∃ p, aware p ∧ alarmed p) := ⟨⟨secure, responses.1⟩, ⟨fearful, responses.2⟩⟩

/-- ST Suppl. 73.1. The day coming like a thief (objection 2). -/
theorem warning_of_an_event_does_not_disclose_its_date_if_multiple_dates_fit_the_warning
    (E : Type)
    (one other sign : E)
    (fits : E → E → Prop)
    (distinctDates : one ≠ other)
    (commonNotice : fits sign one ∧ fits sign other)
    : ¬ (∀ d e, fits sign d → fits sign e → d = e) := fun h => distinctDates (h one other commonNotice.1 commonNotice.2)

/-- ST Suppl. 73.1. Two differently manifested advents (objection 3). -/
theorem the_first_and_second_advents_can_reverse_the_relative_publicity_of_the_event_and_knowledge_of_its_time
    (E : Type)
    (first second : E)
    (publicAppearance timeForeknown : E → Prop)
    (firstAdvent : ¬ publicAppearance first ∧ timeForeknown first)
    (secondAdvent : publicAppearance second ∧ ¬ timeForeknown second)
    : ¬ (∀ e, publicAppearance e → timeForeknown e) ∧ ¬ (∀ e, timeForeknown e → publicAppearance e) := ⟨fun h => secondAdvent.2 (h second secondAdvent.1), fun h => firstAdvent.1 (h first firstAdvent.2)⟩

/-- ST Suppl. 73.1. Luke 21:25 (contrary argument 1). -/
theorem lukes_foretelling_of_signs_supplies_an_existential_claim_without_identifying_every_sign_with_one_of_the_listed_days
    (E : Type)
    (celestialSign : E)
    (foretoldByLuke : E → Prop)
    (luke21 : foretoldByLuke celestialSign)
    : ∃ s, foretoldByLuke s := ⟨celestialSign, luke21⟩

inductive SignInReportedList where
  | highSeas | lowSeas | seasRestored | seaCreatures | birds | fieryStreams | stellarTails
  | earthquake | fourfoldStones | plantsDew | hillsAndBuildings | landAnimals | graves
  | restlessPeople | deathAndResurrection
  deriving DecidableEq
def fifteenReportedSigns : List SignInReportedList :=
  [.highSeas, .lowSeas, .seasRestored, .seaCreatures, .birds, .fieryStreams, .stellarTails,
   .earthquake, .fourfoldStones, .plantsDew, .hillsAndBuildings, .landAnimals, .graves,
   .restlessPeople, .deathAndResurrection]
theorem the_fifteen_reported_signs_form_an_ordered_list_without_an_assertion_that_any_day_will_occur :
    fifteenReportedSigns.length = 15 ∧ fifteenReportedSigns[0]? = some .highSeas ∧
    fifteenReportedSigns[12]? = some .graves ∧ fifteenReportedSigns[14]? = some .deathAndResurrection := by
  decide

/-- ST Suppl. 73.1. The authority of a judge and the limits of a prediction (co.). -/
theorem a_warning_interpretable_in_several_historical_settings_does_not_supply_a_unique_date_for_final_judgment
    (E : Type)
    (sign earlier later : E)
    (fits : E → E → Prop)
    (warns : E → Prop)
    (warning : warns sign)
    (contexts : fits sign earlier ∧ fits sign later)
    (different : earlier ≠ later)
    : warns sign ∧ ¬ (∀ x y, fits sign x → fits sign y → x = y) := ⟨warning, fun h => different (h earlier later contexts.1 contexts.2)⟩

/-- ST Suppl. 73.1. Two harmonizations of Paul with Luke (reply 1). -/
theorem security_before_the_first_warning_and_fear_during_the_final_period_can_coexist_in_sequence
    (E : Type)
    (earlier later : E)
    (feelsSecure alarmed : E → Prop)
    (phases : feelsSecure earlier ∧ ¬ alarmed earlier)
    (warning : alarmed later)
    : earlier ≠ later ∧ feelsSecure earlier := ⟨fun h => phases.2 (h ▸ warning), phases.1⟩

/-- ST Suppl. 73.1. Prophetic timing and the character of appearance (reply 3). -/
theorem public_manifestation_is_compatible_with_a_hidden_date_and_a_hidden_appearance_with_prior_prophetic_notice
    (E : Type)
    (incarnation advent : E)
    (publiclyManifest foretoldTime : E → Prop)
    (first : ¬ publiclyManifest incarnation ∧ foretoldTime incarnation)
    (second : publiclyManifest advent ∧ ¬ foretoldTime advent)
    : (∃ e, ¬ publiclyManifest e ∧ foretoldTime e) ∧ (∃ e, publiclyManifest e ∧ ¬ foretoldTime e) := ⟨⟨incarnation, first⟩, ⟨advent, second⟩⟩

/-- ST Suppl. 73.2. Rabanus and the comparison with the Passion (objection 1). -/
theorem a_true_earlier_darkening_would_not_require_loss_of_light_at_the_moment_of_renewal
    (E : Type)
    (prior arrival : E)
    (deprivedOfLight : E → Prop)
    (rabanusReading : deprivedOfLight prior)
    (renewal : ¬ deprivedOfLight arrival)
    : prior ≠ arrival := fun h => renewal (h ▸ rabanusReading)

/-- ST Suppl. 73.2. Averroes on celestial influence (objection 2). -/
theorem the_end_of_generation_entails_loss_of_light_only_if_light_has_no_other_relevant_perfection
    (E : Type)
    (luminary : E)
    (light generation : E → Prop)
    (sourceScenario : light luminary ∧ ¬ generation luminary)
    : ¬ (∀ s, ¬ generation s → ¬ light s) := fun h => h luminary sourceScenario.2 sourceScenario.1

/-- ST Suppl. 73.2. Motion and light in the medieval cosmos (objection 3). -/
theorem an_analogy_from_the_end_of_motion_to_the_end_of_light_requires_the_same_reason_for_termination
    (E : Type)
    (motion light : E)
    (presupposesImperfection : E → Prop)
    (aristotelianView : presupposesImperfection motion ∧ ¬ presupposesImperfection light)
    : motion ≠ light := fun h => aristotelianView.2 (h ▸ aristotelianView.1)

/-- ST Suppl. 73.2. The two ordinary eclipses (contrary argument 1). -/
theorem the_sources_noncoincidence_rule_for_natural_eclipses_rules_out_treating_simultaneous_darkening_as_two_ordinary_eclipses
    (E : Type)
    (moment : E)
    (ordinarySolar ordinaryLunar : E → Prop)
    (astronomy : ∀ t, ordinarySolar t → ¬ ordinaryLunar t)
    : ¬ (ordinarySolar moment ∧ ordinaryLunar moment) := fun h => astronomy moment h.1 h.2

/-- ST Suppl. 73.2. Isaiah 30:26 and increase of light (contrary argument 2). -/
theorem a_promised_increase_in_light_at_renewal_is_incompatible_with_zero_light_at_that_same_moment
    (before renewal : Nat)
    (increase : before < renewal)
    : 0 < renewal := by omega

/-- ST Suppl. 73.2. Which moment is under consideration? (co.). -/
theorem real_darkening_before_judgment_and_undiminished_light_at_the_moment_of_renewal_are_consistent_with_distinct_times
    (preceding advent : Nat)
    (light : Nat → Nat)
    (distinctPhases : preceding < advent)
    (proposedSign : light preceding = 0)
    (renewal : 0 < light advent)
    : (∃ t, t < advent ∧ light t = 0) ∧ light advent ≠ 0 := ⟨⟨preceding, distinctPhases, proposedSign⟩, Nat.ne_of_gt renewal⟩

/-- ST Suppl. 73.2. An additional end of light (reply 2). -/
theorem a_luminous_perfection_can_remain_for_beauty_even_if_its_role_in_generation_has_ended
    (E : Type)
    (body : E)
    (servesGeneration possessesBeauty emitsLight : E → Prop)
    (otherEnd : possessesBeauty body ∧ ¬ servesGeneration body)
    (continuingLight : ∀ b, possessesBeauty b → emitsLight b)
    : emitsLight body ∧ ¬ servesGeneration body := ⟨continuingLight body otherEnd.1, otherEnd.2⟩

/-- ST Suppl. 73.2. Contrariety, regulation and motion (reply 3). -/
theorem contrary_elemental_action_and_the_regulation_of_contraries_differ_even_if_one_grants_an_end_to_elemental_qualities
    (E : Type)
    (elemental light : E)
    (actsByContrariety : E → Prop)
    (distinction : actsByContrariety elemental ∧ ¬ actsByContrariety light)
    : elemental ≠ light := fun h => distinction.2 (h ▸ distinction.1)

/-- ST Suppl. 73.3. An immutable state and a changing office (objection 1). -/
theorem immutability_of_the_angels_essential_beatitude_does_not_rule_out_a_change_in_their_effects
    (E : Type)
    (before after : E)
    (beatitude effects : E → Nat)
    (stable : beatitude before = beatitude after)
    (changed : effects before ≠ effects after)
    : ¬ (∀ x y, beatitude x = beatitude y → effects x = effects y) := fun h => changed (h before after stable)

/-- ST Suppl. 73.3. Aristotle’s account of wonder and Gregory on angelic vision (objection 2). -/
theorem wonder_at_a_power_beyond_comprehension_does_not_entail_ignorance_of_its_manifestation
    (E : Type)
    (event : E)
    (incomprehensibleSource knownManifestation : E → Prop)
    (distinction : incomprehensibleSource event ∧ knownManifestation event)
    : ¬ (∀ e, incomprehensibleSource e → ¬ knownManifestation e) := fun h => h event distinction.1 distinction.2

/-- ST Suppl. 73.3. Revelation 7:11 and the special order (objection 3). -/
theorem a_common_attendance_does_not_preclude_a_distinctive_function_assigned_to_one_order
    (E : Type)
    (lower other : E)
    (attends particularOffice : E → Prop)
    (present : attends lower ∧ attends other)
    (difference : particularOffice lower ∧ ¬ particularOffice other)
    : ¬ (∀ a, attends a → particularOffice a) ∧ lower ≠ other := ⟨fun h => difference.2 (h other present.2), fun e => difference.2 (e ▸ difference.1)⟩

/-- ST Suppl. 73.3. The pillars in Job 26:11 (contrary argument 1). -/
theorem the_gloss_identifying_the_pillars_with_the_heavenly_powers_transfers_the_predicate_of_trembling
    (E : Type)
    (pillars powers : E)
    (tremble : E → Prop)
    (reading : pillars = powers)
    (job : tremble pillars)
    : tremble powers := reading ▸ job

/-- ST Suppl. 73.3. The powers in Matthew 24:29 (contrary argument 2). -/
theorem the_gospel_prediction_warrants_the_predicate_of_movement_under_its_appropriate_sense
    (E : Type)
    (powers : E)
    (calledMoved : E → Prop)
    (matthew : calledMoved powers)
    : ∃ x, calledMoved x := ⟨powers, matthew⟩

/-- ST Suppl. 73.3. Two meanings of the heavenly powers (co.). -/
theorem the_name_of_an_order_can_select_only_some_angels_even_when_every_angel_shares_the_broader_name_and_wonders
    (E : Type)
    (special other : E)
    (angel particularOrder wonders : E → Prop)
    (shared : angel special ∧ angel other)
    (particular : particularOrder special ∧ ¬ particularOrder other)
    (newManifestation : ∀ a, angel a → wonders a)
    : (wonders special ∧ wonders other) ∧ ¬ (∀ a, angel a → particularOrder a) := ⟨⟨newManifestation special shared.1, newManifestation other shared.2⟩, fun h => particular.2 (h other shared.2)⟩

/-- ST Suppl. 73.3. Effects or a succession of considerations (reply 1). -/
theorem new_consideration_of_an_object_can_coexist_with_an_unchanged_essential_state
    (E : Type)
    (before after object : E)
    (considers : E → E → Prop)
    (essentialState : E → Nat)
    (newConsideration : ¬ considers before object ∧ considers after object)
    (stable : essentialState before = essentialState after)
    : before ≠ after ∧ essentialState before = essentialState after := ⟨fun h => newConsideration.1 (h ▸ newConsideration.2), stable⟩

/-- ST Suppl. 73.3. Wonder before transcendent power (reply 2). -/
theorem an_angel_can_know_a_divine_work_without_comprehending_or_being_able_to_imitate_its_power
    (E : Type)
    (work : E)
    (knows comprehends imitates : E → Prop)
    (manifestation : knows work)
    (limitation : ¬ comprehends work ∧ ¬ imitates work)
    : knows work ∧ ¬ (comprehends work ∨ imitates work) := ⟨manifestation, fun h => h.elim limitation.1 limitation.2⟩

end Aquinas.Supplement
