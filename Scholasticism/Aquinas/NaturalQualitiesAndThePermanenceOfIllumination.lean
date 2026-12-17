import Scholasticism.Aquinas.IlluminationAsAChangeAndTheHistoricalArgumentsAgainstItsBeingABody
import Scholasticism.Aquinas.InstrumentalOperationAndThePresenceOfGrace

namespace Aquinas.Prima

/-- ST I. 67.3, arg. 1 Heat after the removal of fire. -/
theorem the_retention_of_heat_but_not_light_tests_the_proposed_criterion_for_being_a_quality
    (Kind : Type)
    (heat light : Kind)
    (quality persists : Kind → Prop)
    (water : quality heat ∧ persists heat)
    (air : ¬ persists light)
    (test : ∀ x, quality x → persists x)
    : (quality heat ∧ ¬ quality light) ∧ heat ≠ light := by
  exact ⟨⟨water.1,fun h => air (test _ h)⟩,fun e => air (e ▸ water.2)⟩

/-- ST I. 67.3, arg. 2 Privation and opposition. -/
theorem a_privation_cannot_supply_a_positive_contrary_for_light_under_the_objectors_distinction
    (Kind : Type)
    (light dark : Kind)
    (positiveContrary : Kind → Kind → Prop)
    (privative sensibleQuality : Kind → Prop)
    (candidate : ∀ x, positiveContrary light x → x = dark)
    (absence : privative dark)
    (positive : ∀ x y, positiveContrary x y → ¬ privative y)
    (criterion : ∀ x, sensibleQuality x → (∃ y, positiveContrary x y))
    : (¬ (∃ y, positiveContrary light y)) ∧ ¬ sensibleQuality light := by
  have n : ¬ (∃ y, positiveContrary light y) := by
    rintro ⟨y,h⟩
    exact positive _ _ h ((candidate _ h).symm ▸ absence)
  exact ⟨n,fun h => n (criterion _ h)⟩

/-- ST I. 67.3, arg. 3 Generating forms and making colors visible. -/
theorem the_objection_from_generation_and_visibility_requires_measuring_the_causes_power_in_its_own_right
    (Kind : Type)
    (light : Kind)
    (generates actualizesColor sensibleQuality substantial spiritual : Kind → Prop)
    (effects : generates light ∧ actualizesColor light)
    (superior : ∀ x, sensibleQuality x → ¬ generates x)
    (division : sensibleQuality light ∨ substantial light ∨ spiritual light)
    : (¬ sensibleQuality light ∧ (substantial light ∨ spiritual light)) ∧ actualizesColor light := by
  have n := fun h => superior _ h effects.1
  exact ⟨⟨n,division.resolve_left n⟩,effects.2⟩

/-- ST I. 67.3, s. c. What the fire analogy permits. -/
theorem the_damascenes_analogy_of_fire_and_radiance_stops_where_the_sons_distinct_subsistence_begins
    (Kind : Type)
    (light son : Kind)
    (fromSource inseparable properSubsistence naturalQuality : Kind → Prop)
    (analogy : (fromSource light ∧ inseparable light) ∧ (fromSource son ∧ inseparable son))
    (fire : naturalQuality light ∧ ¬ properSubsistence light)
    (person : properSubsistence son)
    : (fromSource light ∧ inseparable light ∧ naturalQuality light ∧ ¬ properSubsistence light) ∧ (fromSource son ∧ inseparable son ∧ properSubsistence son) ∧ ¬ (∀ x, fromSource x → inseparable x → ¬ properSubsistence x) := by
  exact ⟨⟨analogy.1.1,analogy.1.2,fire.1,fire.2⟩,⟨analogy.2.1,analogy.2.2,person⟩,fun law => law _ analogy.2.1 analogy.2.2 person⟩

/-- ST I. 67.3, co. Illumination and the sensible likeness. -/
theorem the_same_air_can_be_actually_luminous_while_transmitting_a_color_without_becoming_that_color
    (Kind : Type)
    (light color : Kind)
    (presentInAir qualifiesAir qualifiesWall : Kind → Prop)
    (medium : presentInAir light ∧ presentInAir color)
    (contrast : qualifiesAir light ∧ ¬ qualifiesAir color)
    (wall : qualifiesWall color)
    : (presentInAir light ∧ qualifiesAir light) ∧ (presentInAir color ∧ qualifiesWall color ∧ ¬ qualifiesAir color) ∧ light ≠ color := by
  exact ⟨⟨medium.1,contrast.1⟩,⟨medium.2,wall,contrast.2⟩,fun e => contrast.2 (e ▸ contrast.1)⟩

/-- ST I. 67.3, co. The natural effect and its object. -/
theorem the_warming_effect_of_sunlight_and_its_direct_visibility_select_an_active_quality_under_the_three_proposals
    (Kind : Type)
    (light : Kind)
    (image substantial quality seen acts heats : Kind → Prop)
    (options : image light ∨ substantial light ∨ quality light)
    (sunlight : heats light)
    (physical : ∀ x, heats x → acts x)
    (sight : seen light)
    (likeness : ∀ x, image x → ¬ acts x)
    (intellect : ∀ x, substantial x → ¬ seen x)
    : (quality light ∧ acts light) ∧ ¬ image light ∧ ¬ substantial light := by
  have effect := physical _ sunlight
  have q := illumination_as_a_natural_quality Kind light image substantial quality seen acts options effect sight likeness intellect
  exact ⟨⟨q,effect⟩,fun h => likeness _ h effect,fun h => intellect _ h sight⟩

/-- ST I. 67.3, co. Why the air survives darkness. -/
theorem the_mediums_survival_in_darkness_excludes_the_shared_light_as_a_species_constituting_form_of_the_sun_under_the_articles_account
    (Kind : Type)
    (sun air : Kind)
    (hasLight substantialLight survivesWithdrawal : Kind → Prop)
    (medium : hasLight air ∧ survivesWithdrawal air)
    (forms : ∀ x y, substantialLight x → hasLight y → substantialLight y)
    (loss : ∀ x, substantialLight x → ¬ survivesWithdrawal x)
    : ¬ substantialLight air ∧ ¬ substantialLight sun := by
  have n := fun h => loss _ h medium.2
  exact ⟨n,fun h => n (forms _ _ h medium.1)⟩

/-- ST I. 67.3, co. Light follows the luminous nature. -/
theorem diversity_of_effects_in_the_article_is_a_sign_of_different_sources_under_the_assumed_uniformity_for_identical_sources
    (Person Kind : Type)
    (first second : Person)
    (nature effect : Person → Kind)
    (observed : effect first ≠ effect second)
    (otherwiseAlike : nature first = nature second → effect first = effect second)
    : nature first ≠ nature second ∧ first ≠ second := by
  exact ⟨fun h => observed (otherwiseAlike h),fun e => observed (congrArg effect e)⟩

/-- ST I. 67.3, co. Cajetan on the sign furnished by the stars. -/
theorem a_luminous_moon_with_a_characteristic_effect_does_not_follow_from_its_distinct_effect_to_be_an_independent_source_of_light
    (Person Kind : Type)
    (sun moon : Person)
    (sourceOf : Person → Person)
    (effect : Person → Kind)
    (selfLuminous : Person → Prop)
    (solar : sourceOf sun = sun)
    (reflected : sourceOf moon = sun)
    (actions : effect sun ≠ effect moon)
    (criterion : ∀ p, selfLuminous p → sourceOf p = p)
    : (sourceOf moon = sourceOf sun ∧ effect moon ≠ effect sun) ∧ ¬ selfLuminous moon ∧ ¬ (∀ x y, effect x ≠ effect y → sourceOf x ≠ sourceOf y) := by
  have diff : sun ≠ moon := fun e => actions (congrArg effect e)
  have same := reflected.trans solar.symm
  exact ⟨⟨same,Ne.symm actions⟩,fun self => diff (reflected.symm.trans (criterion _ self)),fun law => law _ _ actions same.symm⟩

/-- ST I. 67.3, ad 1 Three ways of receiving a quality. -/
theorem a_temporary_residue_of_heat_and_the_immediate_loss_of_light_express_different_degrees_of_dependence_on_the_agent
    (Kind : Type)
    (converted warmed lit : Kind)
    (soon later countsAsQuality : Kind → Prop)
    (full : soon converted ∧ later converted)
    (incomplete : soon warmed ∧ ¬ later warmed)
    (dependent : countsAsQuality lit ∧ ¬ soon lit)
    : (converted ≠ warmed ∧ warmed ≠ lit ∧ converted ≠ lit) ∧ ¬ (∀ x, countsAsQuality x → soon x) := by
  exact ⟨⟨fun e => incomplete.2 (e ▸ full.2),fun e => dependent.2 (e ▸ incomplete.1),fun e => dependent.2 (e ▸ full.1)⟩,fun h => dependent.2 (h _ dependent.1)⟩

/-- ST I. 67.3, ad 2 The first body in the historical cosmology. -/
theorem a_quality_attributed_to_the_first_celestial_agent_without_positive_contrariety_refutes_the_unrestricted_contrary_test
    (Kind : Type)
    (light heat cold : Kind)
    (naturalToFirst quality : Kind → Prop)
    (contrary : Kind → Kind → Prop)
    (celestial : naturalToFirst light)
    (consequence : ∀ x, naturalToFirst x → quality x ∧ ¬ (∃ y, contrary x y))
    (elemental : quality heat ∧ contrary heat cold)
    : (quality light ∧ ¬ (∃ y, contrary light y)) ∧ (quality heat ∧ (∃ y, contrary heat y)) ∧ ¬ (∀ x, quality x → (∃ y, contrary x y)) := by
  have h := consequence _ celestial
  exact ⟨h,⟨elemental.1,⟨cold,elemental.2⟩⟩,fun law => h.2 (law _ h.1)⟩

/-- ST I. 67.3, ad 3 The efficacy of an instrument. -/
theorem light_can_serve_the_generation_of_a_form_in_another_subject_without_itself_being_that_generated_form
    (Person Kind : Type)
    (form : Kind)
    (ray recipient : Person)
    (mediates inheres : Kind → Person → Prop)
    (rendersVisible : Person → Prop)
    (natural : mediates form ray)
    (reception : inheres form recipient)
    (bearers : ray ≠ recipient)
    (oneSubject : ∀ a x y, inheres a x → inheres a y → x = y)
    (colors : rendersVisible ray)
    : (mediates form ray ∧ ¬ inheres form ray) ∧ rendersVisible ray ∧ ¬ (∀ x, mediates form x → inheres form x) := by
  have h := Aquinas.InstrumentalOperationAndThePresenceOfGrace.production_of_a_form_in_a_subject_does_not_require_prior_inherence_of_the_numerically_same_form_in_the_instrument form ray recipient mediates inheres natural reception bearers oneSubject
  exact ⟨h,colors,fun law => h.2 (law _ h.1)⟩

end Aquinas.Prima
