import Scholasticism.Aquinas.TheContingencyOfSocratesRunningAndTheNecessityOfHisMovingIfHeRuns

namespace Aquinas.Prima

/-- ST I. 86.4, arg. 1 A species independent of here and now. -/
theorem an_account_applicable_to_every_time_does_not_make_every_instance_presently_accessible
    (Occasion : Type)
    (present future : Occasion)
    (applies instantiated recognized : Occasion → Prop)
    (common : applies present ∧ applies future)
    (situation : instantiated present ∧ ¬ instantiated future)
    (rule : ∀ x, applies x → instantiated x → recognized x)
    (access : ∀ x, recognized x → instantiated x)
    : (recognized present ∧ ¬ recognized future) ∧ present ≠ future ∧ ¬ (∀ x, applies x → recognized x) := by
  have h := the_same_species_can_be_available_for_a_present_and_a_future_instance_while_only_the_present_instance_now_has_the_represented_nature Occasion present future applies instantiated recognized common situation rule access
  exact ⟨h.1,fun eq => situation.2 (eq ▸ situation.1),h.2⟩

/-- ST I. 86.4, arg. 2 A concurrence during sleep. -/
theorem an_accurate_dream_during_sensory_withdrawal_can_still_depend_on_a_received_sign
    (Occasion : Type)
    (dream : Occasion)
    (withdrawn correct dependsOnSign unaided : Occasion → Prop)
    (report : withdrawn dream ∧ correct dream)
    (sign : dependsOnSign dream)
    (criterion : ∀ d, unaided d → ¬ dependsOnSign d)
    : (withdrawn dream ∧ correct dream ∧ ¬ unaided dream) ∧ ¬ (∀ d, withdrawn d → correct d → unaided d) := by
  have h := fun free => criterion _ free sign
  exact ⟨⟨report.1,report.2,h⟩,fun all => h (all _ report.1 report.2)⟩

/-- ST I. 86.4, arg. 3 A crow whose repeated cry indicates rain. -/
theorem a_birds_call_can_be_a_sign_to_an_observer_without_an_intellectual_prediction_by_the_bird
    (Agent Sign : Type)
    (crow observer : Agent)
    (cry : Sign)
    (makes reads : Agent → Sign → Prop)
    (predicts : Agent → Prop)
    (bird : makes crow cry ∧ ¬ predicts crow)
    (sign : reads observer cry)
    (interpretationRule : ∀ a, reads a cry → predicts a)
    : (predicts observer ∧ ¬ predicts crow) ∧ observer ≠ crow ∧ ¬ (∀ a, makes a cry → predicts a) := by
  have h := interpretationRule _ sign
  exact ⟨⟨h,bird.2⟩,fun eq => bird.2 (eq ▸ h),fun all => bird.2 (all _ bird.1)⟩

/-- ST I. 86.4, s. c. An unannounced future in Ecclesiastes. -/
theorem the_unavailability_of_an_informing_messenger_leaves_open_inference_from_a_known_cause
    (Event Messenger : Type)
    (eclipse : Event)
    (announced : Messenger → Event → Prop)
    (learnedByReport knownFromCause : Event → Prop)
    (silence : ¬ (∃ m, announced m eclipse))
    (dependence : ∀ x, learnedByReport x → (∃ m, announced m x))
    (astronomy : knownFromCause eclipse)
    : (knownFromCause eclipse ∧ ¬ learnedByReport eclipse) ∧ ¬ (∀ x, knownFromCause x → learnedByReport x) := by
  have noReport := fun h => silence (dependence _ h)
  exact ⟨⟨astronomy,noReport⟩,fun all => noReport (all _ astronomy)⟩

/-- ST I. 86.4, co. Temporal succession and the eternal view. -/
theorem a_future_contingent_actually_present_to_the_eternal_view_can_escape_certain_prediction_by_its_human_observer
    (Event Time : Type)
    (event : Event)
    (instant : Time)
    (actual eternal divineKnown : Event → Time → Prop)
    (openCause certain knownCause determined seesPresent : Event → Prop)
    (occurrence : actual event instant ∧ openCause event)
    (includesTime : ∀ x t, actual x t → eternal x t)
    (sight : ∀ x t, eternal x t → divineKnown x t)
    (routes : ∀ x, certain x → (knownCause x ∧ determined x) ∨ seesPresent x)
    (temporal : ∀ x, ¬ seesPresent x)
    (openness : ∀ x, openCause x → ¬ determined x)
    : (divineKnown event instant ∧ ¬ certain event) ∧ ¬ (∀ x t, divineKnown x t → certain x) := by
  have h := an_event_open_in_its_cause_can_be_known_as_present_to_god_without_being_naturally_certain_to_a_created_knower Event Time event instant actual eternal divineKnown openCause certain knownCause determined seesPresent occurrence includesTime sight routes temporal openness
  exact ⟨⟨h.1.1,h.2⟩,fun all => h.2 (all _ _ h.1.1)⟩

/-- ST I. 86.4, co. An eclipse and a likely storm. -/
theorem the_astronomical_eclipse_and_two_possible_weather_outcomes_ground_different_strengths_of_forecast
    (Event Day : Type)
    (eclipse storm : Event)
    (dry : Day)
    (necessary usual certain forecast : Event → Prop)
    (sign rain : Day → Prop)
    (wetCount dryCount : Nat)
    (astronomy : necessary eclipse)
    (weather : usual storm)
    (demonstration : ∀ x, necessary x → certain x)
    (tendency : ∀ x, usual x → forecast x)
    (counts : dryCount < wetCount)
    (exceptionCase : sign dry ∧ ¬ rain dry)
    : (certain eclipse ∧ forecast storm) ∧ (dryCount < wetCount ∧ ¬ (∀ d, sign d → rain d)) := by
  have h := knowledge_from_a_necessary_cause_differs_from_conjecture Event eclipse storm necessary usual certain forecast astronomy weather demonstration tendency
  have rainLimit := a_usual_recovery_can_ground_a_prognosis_while_a_single_compatible_failure_defeats_causal_certainty Day dry sign rain wetCount dryCount counts exceptionCase
  exact ⟨h,rainLimit.1⟩

/-- ST I. 86.4, ad 1 The missing premise of a prediction. -/
theorem a_time_invariant_causal_rule_predicts_the_particular_eclipse_only_if_its_antecedent_is_established_for_that_case
    (Time : Type)
    (appointed other : Time)
    (aligned eclipse : Time → Prop)
    (law : ∀ t, aligned t → eclipse t)
    (calculated : aligned appointed)
    (clearSky : ¬ eclipse other)
    : (eclipse appointed ∧ ¬ aligned other) ∧ ¬ (∀ t, eclipse t) := by
  exact ⟨⟨law _ calculated,fun h => clearSky (law _ h)⟩,fun all => clearSky (all _)⟩

/-- ST I. 86.4, ad 2 Who proposes the thesis about the soul. -/
theorem the_souls_wish_to_foresee_without_the_power_to_do_so_tests_the_innate_divination_thesis_reported_by_augustine
    (Occasion : Type)
    (missed assisted : Occasion)
    (wants foresees aided : Occasion → Prop)
    (failure : wants missed ∧ ¬ foresees missed)
    (disclosure : aided assisted ∧ foresees assisted)
    : ¬ (∀ t, wants t → foresees t) ∧ (∃ t, aided t ∧ foresees t) ∧ missed ≠ assisted := by
  exact ⟨fun all => failure.2 (all _ failure.1),⟨assisted,disclosure⟩,fun e => failure.2 (e.symm ▸ disclosure.2)⟩

/-- ST I. 86.4, ad 2 What the Confessions mean by the power of lot. -/
theorem identical_recorded_birth_configurations_cannot_by_themselves_predict_the_different_lives_in_augustines_account_of_firminus
    (Child Chart : Type)
    (firminus otherChild : Child)
    (chart : Child → Chart)
    (bornFree : Child → Prop)
    (same : chart firminus = chart otherChild)
    (circumstances : bornFree firminus ∧ ¬ bornFree otherChild)
    : firminus ≠ otherChild ∧ ¬ (∃ predictor : Chart → Prop, (∀ c, predictor (chart c) ↔ bornFree c)) := by
  have h := two_results_compatible_with_the_same_observed_cause_defeat_unique_prediction_of_the_contingent_outcome Child Chart firminus otherChild chart bornFree same circumstances
  exact ⟨fun e => circumstances.2 (e ▸ circumstances.1),h⟩

/-- ST I. 86.4, ad 2 A received sign and the power to interpret it. -/
theorem a_sleeper_can_receive_an_image_without_having_natural_access_to_every_cause_of_the_future
    (Occasion : Type)
    (obscure illuminated : Occasion)
    (receives understands : Occasion → Prop)
    (opaqueCase : receives obscure ∧ ¬ understands obscure)
    (disclosedCase : receives illuminated ∧ understands illuminated)
    : (∃ t, receives t ∧ understands t) ∧ ¬ (∀ t, receives t → understands t) ∧ obscure ≠ illuminated := by
  exact ⟨⟨illuminated,disclosedCase⟩,fun all => opaqueCase.2 (all _ opaqueCase.1),fun e => opaqueCase.2 (e.symm ▸ disclosedCase.2)⟩

/-- ST I. 86.4, ad 2 Small bodily movements at night. -/
theorem one_weak_impression_can_register_during_sleep_while_falling_below_the_waking_threshold
    (signal nightThreshold dayThreshold : Nat)
    (night : nightThreshold ≤ signal)
    (daytime : signal < dayThreshold)
    : nightThreshold < dayThreshold ∧ (nightThreshold ≤ signal ∧ ¬ dayThreshold ≤ signal) := by omega

/-- ST I. 86.4, ad 3 A sign and a deliberated act. -/
theorem the_animal_response_and_the_action_revised_after_deliberation_need_not_track_the_same_physical_impression_equally
    (Agent : Type)
    (bird human : Agent)
    (affected displays revises : Agent → Prop)
    (exposure : affected bird ∧ affected human)
    (instinct : ∀ x, affected x → ¬ revises x → displays x)
    (overrideRule : ∀ x, revises x → ¬ displays x)
    (contrast : ¬ revises bird ∧ revises human)
    : (displays bird ∧ ¬ displays human) ∧ ¬ (∀ x, affected x → displays x) := by
  have h := overrideRule _ contrast.2
  exact ⟨⟨instinct _ exposure.1 contrast.1,h⟩,fun all => h (all _ exposure.2)⟩

end Aquinas.Prima
