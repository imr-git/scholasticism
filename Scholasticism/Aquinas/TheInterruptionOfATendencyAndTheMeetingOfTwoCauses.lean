import Scholasticism.Aquinas.TheTimeOfAnAppearanceAndThePowerOverAnAgent

namespace Aquinas.Prima

/-- ST I. 115.6, arg. 1 What the sufficient cause includes. -/
theorem the_necessity_of_an_effect_follows_from_a_necessary_configuration_only_if_its_presence_is_sufficient_on_every_admitted_course
    (Course : Type)
    (configuration effect : Course → Prop)
    (necessity : ∀ h, configuration h)
    (complete : ∀ h, configuration h → effect h)
    : (∀ h, effect h) ∧ ¬ (∃ h, ¬ effect h) := by
  have all : ∀ h, effect h := fun h => complete _ (necessity h)
  exact ⟨all,fun ⟨h,n⟩ => n (all h)⟩

/-- ST I. 115.6, arg. 2 What total subjection would mean. -/
theorem being_within_an_agents_range_is_weaker_than_having_every_disposition_that_its_effect_requires
    (Material : Type)
    (obstructed : Material)
    (inRange disposed changed : Material → Prop)
    (domain : inRange obstructed)
    (lack : ¬ disposed obstructed)
    (requirement : ∀ m, changed m → disposed m)
    : (inRange obstructed ∧ ¬ changed obstructed) ∧ ¬ (∀ m, inRange m → changed m) := by
  have n := fun h => lack (requirement _ h)
  exact ⟨⟨domain,n⟩,fun all => n (all _ domain)⟩

/-- ST I. 115.6, arg. 3 The second celestial principle. -/
theorem accounting_for_both_the_obstacle_and_the_process_does_not_yet_account_for_their_meeting_on_every_course
    (Course : Type)
    (crossing clear : Course)
    (tendency obstacle meets : Course → Prop)
    (first : tendency crossing ∧ obstacle crossing ∧ meets crossing)
    (second : tendency clear ∧ obstacle clear ∧ ¬ meets clear)
    : (tendency clear ∧ obstacle clear ∧ crossing ≠ clear) ∧ ¬ (∀ c, tendency c → obstacle c → meets c) := by
  exact ⟨⟨second.1,second.2.1,fun e => second.2.2 (e ▸ first.2.2)⟩,fun all => second.2.2 (all _ second.1 second.2.1)⟩

/-- ST I. 115.6, s. c. The analogy in On Divination in Sleep. -/
theorem a_weather_sign_may_be_present_even_when_a_stronger_intervening_motion_prevents_what_it_indicates
    (Occasion : Type)
    (forecast : Occasion)
    (sign interrupted eventuates : Occasion → Prop)
    (appears : sign forecast)
    (change : interrupted forecast)
    (obstruction : ∀ e, interrupted e → ¬ eventuates e)
    : (sign forecast ∧ ¬ eventuates forecast) ∧ ¬ (∀ e, sign e → eventuates e) := by
  have n := fun h => obstruction _ change h
  exact ⟨⟨appears,n⟩,fun all => n (all _ appears)⟩

/-- ST I. 115.6, co. The reading action and the reading choice. -/
theorem choosing_against_a_bodily_inclination_and_executing_an_intervention_in_another_body_have_distinct_conditions
    (Course : Type)
    (carried blocked : Course)
    (chooses executes prevents : Course → Prop)
    (intention : chooses carried ∧ chooses blocked)
    (action : executes carried ∧ ¬ executes blocked)
    (efficacy : ∀ c, executes c → prevents c)
    (route : ∀ c, prevents c → executes c)
    : (chooses carried ∧ prevents carried ∧ chooses blocked ∧ ¬ prevents blocked) ∧ ¬ (∀ c, chooses c → prevents c) := by
  have n := fun p => action.2 (route _ p)
  exact ⟨⟨intention.1,efficacy _ action.1,intention.2,n⟩,fun all => n (all _ intention.2)⟩

/-- ST I. 115.6, co. The fire and the fuel. -/
theorem falling_fire_and_available_fuel_can_have_explanations_on_two_courses_although_only_one_meeting_results_in_burning
    (Course : Type)
    (strike miss : Course)
    (falling fuel meets burns : Course → Prop)
    (contact : falling strike ∧ fuel strike ∧ meets strike)
    (apart : falling miss ∧ fuel miss ∧ ¬ meets miss)
    (fire : ∀ x, burns x ↔ falling x ∧ fuel x ∧ meets x)
    : (burns strike ∧ ¬ burns miss ∧ strike ≠ miss) ∧ ¬ (∀ x, falling x → fuel x → burns x) := by
  have h := separate_causal_tendencies_do_not_necessitate_their_coincidence Course strike miss falling fuel meets burns contact apart fire
  exact ⟨⟨h.1,h.2,fun e => h.2 (e ▸ h.1)⟩,fun all => h.2 (all _ apart.1 apart.2.1)⟩

/-- ST I. 115.6, co. The white musician. -/
theorem causal_explanations_for_whiteness_and_musicianship_do_not_require_a_single_per_se_natural_cause_of_their_conjunction
    (Feature : Type)
    (white musical conjunction : Feature)
    (perSeUnity hasSpecificCause : Feature → Prop)
    (parts : hasSpecificCause white ∧ hasSpecificCause musical)
    (incidental : ¬ perSeUnity conjunction)
    (explanatoryScope : ∀ x, hasSpecificCause x → perSeUnity x)
    : (hasSpecificCause white ∧ hasSpecificCause musical ∧ ¬ hasSpecificCause conjunction) ∧ conjunction ≠ white ∧ conjunction ≠ musical := by
  have n := fun h => incidental (explanatoryScope _ h)
  exact ⟨⟨parts.1,parts.2,n⟩,fun e => n (e ▸ parts.1),fun e => n (e ▸ parts.2)⟩

/-- ST I. 115.6, ad 1 The intermediate cause. -/
theorem a_regular_higher_influence_does_not_secure_every_outcome_if_the_particular_cause_through_which_it_acts_can_fail
    (Course : Type)
    (failed : Course)
    (above operative effect : Course → Prop)
    (present : above failed)
    (failure : ¬ operative failed)
    (through : ∀ h, effect h → operative h)
    : (above failed ∧ ¬ effect failed) ∧ ¬ (∀ h, above h → effect h) := by
  have n := fun f => failure (through _ f)
  exact ⟨⟨present,n⟩,fun all => n (all _ present)⟩

/-- ST I. 115.6, ad 2 Dacia and Ethiopia. -/
theorem unequal_heating_at_two_locations_refutes_an_outcome_rule_depending_on_the_identity_of_the_sun_alone
    (Place Source : Type)
    (dacia ethiopia : Place)
    (source : Place → Source)
    (heating : Place → Nat)
    (common : source dacia = source ethiopia)
    (contrast : heating dacia ≠ heating ethiopia)
    : dacia ≠ ethiopia ∧ ¬ (∀ x y, source x = source y → heating x = heating y) := by
  exact ⟨fun e => contrast (congrArg heating e),fun law => contrast (law _ _ common)⟩

/-- ST I. 115.6, ad 3 The scope of the causal answer. -/
theorem a_causal_history_for_an_obstruction_does_not_entail_a_per_se_cause_pairing_it_with_this_particular_tendency
    (Course : Type)
    (hit miss : Course)
    (obstacleOrigin contact : Course → Prop)
    (first : obstacleOrigin hit ∧ contact hit)
    (later : obstacleOrigin miss ∧ ¬ contact miss)
    : (obstacleOrigin hit ∧ obstacleOrigin miss ∧ hit ≠ miss) ∧ ¬ (∀ x, obstacleOrigin x → contact x) := by
  exact ⟨⟨first.1,later.1,fun e => later.2 (e ▸ first.2)⟩,fun rule => later.2 (rule _ later.1)⟩

end Aquinas.Prima
