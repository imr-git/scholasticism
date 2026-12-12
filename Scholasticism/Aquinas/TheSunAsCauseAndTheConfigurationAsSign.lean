import Scholasticism.Aquinas.WhyAquinasCallsNaturalPowersSeminalReasons

namespace Aquinas.Prima

/-- ST I. 115.3, arg. 1 What the heavens indicate. -/
theorem indicating_changes_in_the_weather_and_producing_them_are_distinct_relations_in_the_damascenes_statement
    (Event : Type)
    (rain : Event)
    (indicated independentlyCaused : Event → Prop)
    (observation : indicated rain)
    (distinction : ¬ independentlyCaused rain)
    : (∃ x, indicated x ∧ ¬ independentlyCaused x) ∧ ¬ (∀ x, indicated x → independentlyCaused x) := by
  exact ⟨⟨rain,observation,distinction⟩,fun all => distinction (all _ observation)⟩

/-- ST I. 115.3, arg. 2 The sufficiency premise. -/
theorem a_local_agent_and_patient_establish_sufficiency_in_their_own_order_only_if_no_further_active_condition_is_needed
    (Occasion : Type)
    (caseOne : Occasion)
    (agent patient further occurs : Occasion → Prop)
    (localPair : agent caseOne ∧ patient caseOne)
    (missing : ¬ further caseOne)
    (need : ∀ e, occurs e → further e)
    : (agent caseOne ∧ patient caseOne ∧ ¬ occurs caseOne) ∧ ¬ (∀ e, agent e → patient e → occurs e) := by
  have n := fun h => missing (need _ h)
  exact ⟨⟨localPair.1,localPair.2,n⟩,fun all => n (all _ localPair.1 localPair.2)⟩

/-- ST I. 115.3, arg. 3 What kind of likeness?. -/
theorem the_inference_from_an_unshared_elemental_quality_needs_the_claim_that_all_causal_likeness_is_likeness_in_species
    (Cause Effect : Type)
    (body : Cause)
    (warmth : Effect)
    (produces hasAsQuality : Cause → Effect → Prop)
    (absent : ¬ hasAsQuality body warmth)
    (sameMode : ∀ c e, produces c e → hasAsQuality c e)
    : ¬ produces body warmth := by
  exact fun h => absent (sameMode _ _ h)

/-- ST I. 115.3, arg. 4 Augustine’s twins. -/
theorem two_twins_of_different_sexes_under_one_assigned_configuration_refute_a_single_valued_inference_from_that_configuration
    (Twin Sign Outcome : Type)
    (elder younger : Twin)
    (sign : Twin → Sign)
    (outcome : Twin → Outcome)
    (oneSky : sign elder = sign younger)
    (twoCases : outcome elder ≠ outcome younger)
    : elder ≠ younger ∧ ¬ (∃ predict : Sign → Outcome, predict (sign elder) = outcome elder ∧ predict (sign younger) = outcome younger) := by
  refine ⟨fun e => twoCases (congrArg outcome e),?_⟩
  rintro ⟨predict,h,k⟩
  exact twoCases (h.symm.trans ((congrArg predict oneSky).trans k))

/-- ST I. 115.3, s. c. Governance and sunlight. -/
theorem a_single_contribution_of_sunlight_to_the_life_of_a_plant_proves_a_celestial_contribution_without_proving_universal_causality
    (Body Event : Type)
    (sun : Body)
    (growth : Event)
    (above : Body → Prop)
    (contributes : Body → Event → Prop)
    (location : above sun)
    (sunlight : contributes sun growth)
    : (∃ s e, above s ∧ contributes s e) ∧ ¬ (∀ s e, above s → ¬ contributes s e) := by
  exact ⟨⟨sun,growth,location,sunlight⟩,fun n => n _ _ location sunlight⟩

/-- ST I. 115.3, co. Variation and an unvarying kind of motion. -/
theorem tracing_diverse_changes_to_uniform_celestial_motion_requires_both_the_historical_ranking_and_the_causal_principle
    (Body : Type)
    (heaven element : Body)
    (lessVariable source : Body → Body → Prop)
    (onlyLocal varied : Body → Prop)
    (cosmos : onlyLocal heaven)
    (changes : varied element)
    (rank : ∀ x y, onlyLocal x → varied y → lessVariable x y)
    (reduction : ∀ x y, lessVariable x y → source x y)
    : lessVariable heaven element ∧ source heaven element := by
  exact ⟨rank _ _ cosmos changes,the_celestial_causal_order_depends_on_a_historical_physical_premise Body heaven element lessVariable source onlyLocal varied cosmos changes rank reduction⟩

/-- ST I. 115.3, ad 1 The first cause in Aquinas’s gloss on John. -/
theorem denying_that_the_stars_are_first_causes_of_generation_leaves_open_their_subordinate_bodily_influence
    (Cause : Type)
    (sun : Cause)
    (first bodilyCause divine : Cause → Prop)
    (dependent : bodilyCause sun ∧ ¬ first sun)
    (deity : ∀ x, divine x → first x)
    : (bodilyCause sun ∧ ¬ divine sun) ∧ ¬ (∀ x, bodilyCause x → first x) := by
  exact ⟨⟨dependent.1,fun d => dependent.2 (deity _ d)⟩,fun h => dependent.2 (h _ dependent.1)⟩

/-- ST I. 115.3, ad 2 Presence and absence of the further cause. -/
theorem an_unchanging_separate_pattern_alone_cannot_explain_temporal_variation_under_a_rule_making_it_the_sufficient_determiner
    (Season Pattern : Type)
    (first second : Season)
    (ideal : Season → Pattern)
    (grows : Season → Prop)
    (fixed : ideal first = ideal second)
    (varied : grows first ∧ ¬ grows second)
    : first ≠ second ∧ ¬ (∀ a b, ideal a = ideal b → grows a → grows b) := by
  exact ⟨fun e => varied.2 (e ▸ varied.1),fun h => varied.2 (h _ _ fixed varied.1)⟩

/-- ST I. 115.3, ad 3 Specific and causal likeness. -/
theorem having_the_power_to_produce_a_kind_of_effect_does_not_require_membership_in_the_species_of_the_effect
    (Being Species : Type)
    (cause effect : Being)
    (speciesOf : Being → Species)
    (produces likeInPower : Being → Being → Prop)
    (generation : produces cause effect)
    (principle : ∀ x y, produces x y → likeInPower x y)
    (diverse : speciesOf cause ≠ speciesOf effect)
    : (likeInPower cause effect ∧ cause ≠ effect) ∧ ¬ (∀ x y, likeInPower x y → speciesOf x = speciesOf y) := by
  have s := principle _ _ generation
  exact ⟨⟨s,fun e => diverse (congrArg speciesOf e)⟩,fun all => diverse (all _ _ s)⟩

/-- ST I. 115.3, ad 4 Why the horoscope cannot settle even a bodily outcome. -/
theorem the_same_input_can_yield_different_results_when_the_result_also_depends_on_the_disposition_of_the_recipient
    (Twin Sky Material Result : Type)
    (first second : Twin)
    (sky : Twin → Sky)
    (disposition : Twin → Material)
    (outcome : Twin → Result)
    (resultFrom : Sky → Material → Result)
    (configuration : sky first = sky second)
    (difference : outcome first ≠ outcome second)
    (reception : ∀ x, outcome x = resultFrom (sky x) (disposition x))
    : disposition first ≠ disposition second ∧ ¬ (∀ x y, sky x = sky y → outcome x = outcome y) := by
  constructor
  · intro same
    apply difference
    rw [reception first,reception second,configuration,same]
  · exact fun law => difference (law _ _ configuration)

end Aquinas.Prima
