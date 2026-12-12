import Scholasticism.Aquinas.ThePotenciesOfElementalAndHeavenlyMatterInAncientPhysics

namespace Aquinas.Prima

/-- ST I. 66.3, arg. 1 What follows from no observed motion?. -/
theorem the_absence_of_an_observed_motion_rules_out_a_sensible_heaven_only_if_its_existence_entails_an_observable_effect
    (Kind : Type)
    (heaven : Kind)
    (existsInOrder sensible moving detected : Kind → Prop)
    (body : ∀ x, existsInOrder x → sensible x)
    (mobile : ∀ x, sensible x → moving x)
    (observable : ∀ x, moving x → detected x)
    (observation : ¬ detected heaven)
    : ¬ moving heaven ∧ ¬ existsInOrder heaven := by
  have n := fun h => observation (observable _ h)
  exact ⟨n,fun h => n (mobile _ (body _ h))⟩

/-- ST I. 66.3, arg. 2 A cause of motion. -/
theorem unmovedness_excludes_the_highest_bodily_governor_under_the_premise_that_every_bodily_influence_requires_motion_in_its_source
    (Kind : Type)
    (heaven : Kind)
    (highest influences moves : Kind → Prop)
    (order : ∀ x, highest x → influences x)
    (physical : ∀ x, influences x → moves x)
    (stable : ¬ moves heaven)
    : ¬ influences heaven ∧ ¬ highest heaven := by
  have n := fun h => stable (physical _ h)
  exact ⟨n,fun h => n (order _ h)⟩

/-- ST I. 66.3, arg. 3 Beyond the bodily world. -/
theorem intellectual_attainment_of_an_eternal_object_excludes_a_designated_bodily_place_only_if_designation_means_necessity
    (Person Kind : Type)
    (mind : Person)
    (region : Kind)
    (knowsEternal : Person → Prop)
    (necessaryPlace appropriate : Person → Kind → Prop)
    (contemplation : knowsEternal mind)
    (abstraction : ∀ p l, knowsEternal p → ¬ necessaryPlace p l)
    (transfer : ∀ p l, appropriate p l → necessaryPlace p l)
    : ¬ necessaryPlace mind region ∧ ¬ appropriate mind region := by
  have n := abstraction mind region contemplation
  exact ⟨n,fun h => n (transfer _ _ h)⟩

/-- ST I. 66.3, arg. 4 Testing the luminous heaven by night. -/
theorem a_totally_luminous_heaven_would_exclude_night_if_its_brightness_always_illuminated_the_lower_air
    (Kind : Type)
    (night : Kind)
    (admitsEmpyrean : Prop)
    (airLit : Kind → Prop)
    (light : admitsEmpyrean → (∀ t, airLit t))
    (nightfall : ¬ airLit night)
    : ¬ admitsEmpyrean ∧ ¬ (∀ t, airLit t) := by
  have n : ¬ (∀ t, airLit t) := fun all => nightfall (all night)
  exact ⟨fun h => n (light h),n⟩

/-- ST I. 66.3, s. c. The gloss read under Strabo’s name. -/
theorem the_initial_heaven_identified_by_the_gloss_cannot_be_the_second_day_firmament_and_is_named_fiery_on_account_of_brightness
    (Person Kind : Type)
    (upper firmament : Person)
    (first second : Kind)
    (starts : Person → Kind)
    (filled calledFiery bright : Person → Prop)
    (different : first ≠ second)
    (opening : starts upper = first)
    (next : starts firmament = second)
    (angels : filled upper)
    (naming : calledFiery upper)
    (splendor : ∀ x, calledFiery x → bright x)
    : (upper ≠ firmament ∧ filled upper) ∧ bright upper := by
  have h := the_empyrean_of_the_initial_gloss_and_the_firmament_of_the_second_day_are_distinguished_by_their_different_beginnings Person Kind upper firmament first second starts filled different opening next angels
  exact ⟨h.1,splendor _ naming⟩

/-- ST I. 66.3, co. Two arguments for a luminous region. -/
theorem the_firmament_reading_and_basils_rejection_of_primordial_darkness_offer_independent_reasons_for_an_abode_of_light
    (Kind : Type)
    (dayReading basil : Kind)
    (arguesFromFirmament arguesFromOuterLight acceptsDwelling : Kind → Prop)
    (gloss : arguesFromFirmament dayReading ∧ ¬ arguesFromOuterLight dayReading)
    (homily : arguesFromOuterLight basil)
    (reasons : ∀ r, arguesFromFirmament r ∨ arguesFromOuterLight r → acceptsDwelling r)
    : (acceptsDwelling dayReading ∧ acceptsDwelling basil) ∧ dayReading ≠ basil := by
  exact ⟨⟨reasons _ (Or.inl gloss.1),reasons _ (Or.inr homily)⟩,fun e => gloss.2 (e.symm ▸ homily)⟩

/-- ST I. 66.3, co. How strong are the two reasons?. -/
theorem a_reading_of_darkness_as_a_privation_in_a_deliberate_order_does_not_require_a_created_dark_substance_or_an_exterior_source_of_light
    (Kind : Type)
    (stage : Kind)
    (unlit hasDarkSubstance beforeLight : Kind → Prop)
    (first : unlit stage ∧ beforeLight stage)
    (privation : ∀ t, unlit t → ¬ hasDarkSubstance t)
    : (beforeLight stage ∧ ¬ hasDarkSubstance stage) ∧ ¬ (∀ t, beforeLight t → hasDarkSubstance t) := by
  have n := privation _ first.1
  exact ⟨⟨first.2,n⟩,fun all => n (all _ first.2)⟩

/-- ST I. 66.3, co. The parallel between spiritual and bodily glory. -/
theorem spiritual_glory_in_the_angels_and_the_promised_renewal_of_bodies_give_a_reason_of_fittingness_for_an_initial_bodily_sign
    (Kind : Type)
    (spiritual bodily : Kind)
    (futureGlory initialGlory fittingSign actualSign : Kind → Prop)
    (promise : futureGlory spiritual ∧ futureGlory bodily)
    (angels : initialGlory spiritual)
    (analogy : ∀ x y, futureGlory x → initialGlory x → futureGlory y → fittingSign y)
    : fittingSign bodily ∧ ((∀ x, fittingSign x → actualSign x) → actualSign bodily) := by
  have f := analogy _ _ promise.1 angels promise.2
  exact ⟨f,fun all => all _ f⟩

/-- ST I. 66.3, co. An older use of the same name. -/
theorem porphyrys_empyrean_and_the_later_glosss_empyrean_do_not_refer_to_the_same_heaven_on_aquinass_interpretation
    (Kind : Type)
    (report later star upper : Kind)
    (signifies : Kind → Kind)
    (usesName : Kind → Prop)
    (porphyry : usesName report ∧ signifies report = star)
    (gloss : usesName later ∧ signifies later = upper)
    (objects : star ≠ upper)
    : (usesName report ∧ usesName later ∧ signifies report ≠ signifies later) ∧ ¬ (∀ x y, usesName x → usesName y → signifies x = signifies y) := by
  have n : signifies report ≠ signifies later := fun e => objects (porphyry.2.symm.trans (e.trans gloss.2))
  exact ⟨⟨porphyry.1,gloss.1,n⟩,fun all => n (all _ _ porphyry.1 gloss.1)⟩

/-- ST I. 66.3, ad 1 Which state of the world?. -/
theorem a_rule_connecting_sensible_bodies_to_motion_in_the_present_order_does_not_cover_a_bodily_sign_of_the_final_order
    (Kind : Type)
    (now glory : Kind)
    (ordinary inMotion sensible : Kind → Prop)
    (present : ordinary now ∧ sensible now)
    (rule : ∀ s, ordinary s → sensible s → inMotion s)
    (full : sensible glory ∧ ¬ inMotion glory)
    : (inMotion now ∧ sensible glory ∧ ¬ inMotion glory) ∧ ¬ (∀ s, sensible s → inMotion s) := by
  exact ⟨⟨rule _ present.1 present.2,full⟩,fun all => full.2 (all _ full.1)⟩

/-- ST I. 66.3, ad 2 Two opinions about influence. -/
theorem imparting_a_stable_causal_capacity_to_a_moving_body_need_not_be_a_successive_change_in_the_giver
    (Kind : Type)
    (upper lower : Kind)
    (fixedGift influences : Kind → Kind → Prop)
    (moves : Kind → Prop)
    (endowment : fixedGift upper lower)
    (stable : ¬ moves upper)
    (received : moves lower)
    (causal : ∀ a b, fixedGift a b → influences a b)
    : (influences upper lower ∧ moves lower ∧ ¬ moves upper) ∧ ¬ (∀ a b, influences a b → moves a) := by
  have h := causal _ _ endowment
  exact ⟨⟨h,received,stable⟩,fun all => stable (all _ _ h)⟩

/-- ST I. 66.3, ad 3 Appropriateness and need. -/
theorem the_fitness_of_a_bright_place_for_contemplation_can_hold_without_making_that_place_a_prerequisite_for_the_intellectual_act
    (Person Kind : Type)
    (mind : Person)
    (heaven : Kind)
    (inward : Person → Prop)
    (bright : Kind → Prop)
    (fitting needs : Person → Kind → Prop)
    (vision : inward mind)
    (light : bright heaven)
    (likeness : ∀ p l, inward p → bright l → fitting p l)
    (independence : ¬ needs mind heaven)
    : (fitting mind heaven ∧ ¬ needs mind heaven) ∧ ¬ (∀ p l, fitting p l → needs p l) := by
  have f := likeness _ _ vision light
  exact ⟨⟨f,independence⟩,fun all => independence (all _ _ f)⟩

/-- ST I. 66.3, ad 4 Opacity, rays and glory. -/
theorem seeing_stars_through_intervening_heavens_excludes_universal_opacity_but_does_not_make_every_kind_of_splendor_illuminate_the_air
    (Kind : Type)
    (star upper : Kind)
    (visibleBeyond bright illuminesAir : Kind → Prop)
    (starlight : visibleBeyond star)
    (empyrean : bright upper)
    (possibleMode : ¬ illuminesAir upper)
    : ¬ (∀ x, ¬ visibleBeyond x) ∧ (bright upper ∧ ¬ illuminesAir upper) ∧ ¬ (∀ x, bright x → illuminesAir x) := by
  exact ⟨fun all => all _ starlight,⟨empyrean,possibleMode⟩,fun all => possibleMode (all _ empyrean)⟩

end Aquinas.Prima
