import Scholasticism.Aquinas.TheGatheringOfWatersTheAppearanceOfLandAndTheOrderOfFormation

namespace Aquinas.Prima

/-- ST I. 69.2, arg. 1 Plants and animals as living things. -/
theorem the_placement_of_animals_among_the_works_of_adornment_extends_to_plants_only_if_life_alone_controls_the_division
    (Kind : Type)
    (plant animal : Kind)
    (living adorns : Kind → Prop)
    (cases : living plant ∧ living animal ∧ adorns animal)
    (rule : ∀ x, living x → adorns x)
    : (adorns plant ∧ adorns animal) ∧ (¬ adorns plant → ¬ (∀ x, living x → adorns x)) := by
  exact ⟨⟨rule _ cases.1,cases.2.2⟩,fun n law => n (law _ cases.1)⟩

/-- ST I. 69.2, arg. 2 Which part of the curse is later?. -/
theorem assigning_the_origin_of_every_thorn_to_the_curse_requires_identifying_its_first_existence_with_its_penal_role
    (origin curse punishment : Nat)
    (after : 3 < curse)
    (penal : punishment = curse)
    (reading : origin = punishment)
    : 3 < origin ∧ origin ≠ 3 := by
  have e := reading.trans penal
  have h : 3 < origin := e.symm ▸ after
  exact ⟨h,Nat.ne_of_gt h⟩

/-- ST I. 69.2, arg. 3 Plants, metals, and stone. -/
theorem attachment_to_earth_gives_an_argument_from_minerals_to_plants_only_if_attachment_decides_mention
    (Kind : Type)
    (plant stone : Kind)
    (attached mentioned : Kind → Prop)
    (earth : attached plant ∧ attached stone)
    (silence : ¬ mentioned stone)
    (test : ∀ x y, attached x → attached y → (mentioned x ↔ mentioned y))
    : ¬ mentioned plant ∧ (mentioned plant → ¬ (∀ x y, attached x → attached y → (mentioned x ↔ mentioned y))) := by
  exact ⟨fun h => silence ((test _ _ earth.1 earth.2).1 h),fun h law => silence ((law _ _ earth.1 earth.2).1 h)⟩

/-- ST I. 69.2, s. c. The earth brings forth vegetation. -/
theorem the_day_three_boundary_assigns_the_earths_bringing_forth_vegetation_to_that_day_without_resolving_its_mode
    (Kind : Type)
    (bringingForth closing : Kind)
    (inUnitOf : Kind → Nat)
    (sameWork : Kind → Kind → Prop)
    (framing : sameWork bringingForth closing)
    (numbered : inUnitOf closing = 3)
    (unity : ∀ x y, sameWork x y → inUnitOf x = inUnitOf y)
    : inUnitOf bringingForth = 3 ∧ inUnitOf bringingForth = inUnitOf closing := by
  have e := unity _ _ framing
  exact ⟨e.trans numbered,e⟩

/-- ST I. 69.2, co. Two deficiencies of earth. -/
theorem exposing_the_land_remedies_its_concealment_while_vegetation_supplies_a_second_perfection
    (Kind : Type)
    (bare clothed : Kind)
    (visible vegetated : Kind → Prop)
    (uncovered : visible bare ∧ ¬ vegetated bare)
    (finalState : vegetated clothed ∧ visible clothed)
    : (visible bare ∧ visible clothed ∧ bare ≠ clothed) ∧ ¬ (∀ x, visible x → vegetated x) := by
  exact ⟨⟨uncovered.1,finalState.2,fun e => uncovered.2 (e.symm ▸ finalState.1)⟩,fun law => uncovered.2 (law _ uncovered.1)⟩

/-- ST I. 69.2, co. The day-three power and later sprouting. -/
theorem a_power_present_in_the_earth_before_sprouting_satisfies_augustines_causal_reading_of_genesis_one_and_two
    (Kind : Type)
    (power plant : Kind)
    (bestowed onThird sprouts causallyPresent alreadySprouted : Kind → Prop)
    (source : Kind → Kind → Prop)
    (institution : onThird power)
    (gift : ∀ x, onThird x → bestowed x)
    (productive : source power plant)
    (causes : ∀ x y, bestowed x → source x y → causallyPresent y)
    (later : sprouts plant)
    (prior : ¬ alreadySprouted plant)
    : (causallyPresent plant ∧ sprouts plant ∧ ¬ alreadySprouted plant) ∧ ¬ (∀ x, causallyPresent x → alreadySprouted x) := by
  have h := causal_institution_is_distinct_from_actual_germination Kind power plant bestowed onThird sprouts source causallyPresent institution gift productive causes later
  exact ⟨⟨h.1,h.2,prior⟩,fun law => prior (law _ h.1)⟩

/-- ST I. 69.2, co. Rest and continuing action. -/
theorem rest_from_instituting_a_new_kind_can_coexist_with_continuing_to_govern_its_propagation
    (Kind : Type)
    (germination : Kind)
    (occurs governed newlyInstituted : Kind → Prop)
    (operation : occurs germination ∧ governed germination)
    (rest : ∀ x, occurs x → ¬ newlyInstituted x)
    : (governed germination ∧ ¬ newlyInstituted germination) ∧ ¬ (∀ x, governed x → newlyInstituted x) := by
  have n := rest _ operation.1
  exact ⟨⟨operation.2,n⟩,fun law => n (law _ operation.2)⟩

/-- ST I. 69.2, co. Actual parents and later propagation. -/
theorem first_actual_plants_of_a_kind_can_precede_their_seed_propagated_descendants_under_the_other_exposition
    (Person Kind : Type)
    (parent offspring : Person)
    (species : Person → Kind)
    (arose : Person → Nat)
    (propagates : Person → Person → Prop)
    (order : arose parent < arose offspring)
    (stock : propagates parent offspring)
    (like : ∀ x y, propagates x y → species x = species y)
    : (species parent = species offspring ∧ parent ≠ offspring) ∧ ¬ (∀ x y, species x = species y → arose x = arose y) := by
  have k := like _ _ stock
  have n := Nat.ne_of_lt order
  exact ⟨⟨k,fun e => n (congrArg arose e)⟩,fun law => n (law _ _ k)⟩

/-- ST I. 69.2, ad 1 How plant life appears. -/
theorem a_rooted_plant_can_be_alive_without_displaying_the_motion_and_sensation_that_mark_animals_to_an_observer
    (Kind : Type)
    (plant animal : Kind)
    (alive moves senses rooted : Kind → Prop)
    (vegetation : alive plant ∧ rooted plant ∧ ¬ moves plant ∧ ¬ senses plant)
    (creature : alive animal ∧ moves animal ∧ senses animal)
    : (alive plant ∧ rooted plant ∧ plant ≠ animal) ∧ ¬ (∀ x, alive x → moves x ∨ senses x) := by
  exact ⟨⟨vegetation.1,vegetation.2.1,fun e => vegetation.2.2.1 (e.symm ▸ creature.2.1)⟩,fun law => (law _ vegetation.1).elim vegetation.2.2.1 vegetation.2.2.2⟩

/-- ST I. 69.2, ad 2 The force of for you. -/
theorem the_thorns_in_a_cultivated_field_can_become_penal_for_a_person_without_the_first_creation_of_their_kind_at_the_fall
    (Kind : Type)
    (innocence fall : Kind)
    (kindPresent penalForFarmer : Kind → Prop)
    (kind : kindPresent innocence)
    (peace : ¬ penalForFarmer innocence)
    (curse : penalForFarmer fall)
    (continued : kindPresent fall)
    : (innocence ≠ fall ∧ ¬ (∀ t, kindPresent t → penalForFarmer t)) ∧ (kindPresent fall ∧ penalForFarmer fall) := by
  have h := Lombard.becoming_harmful_after_the_fall_does_not_date_the_creation_of_the_animal innocence fall kindPresent penalForFarmer kind peace curse
  exact ⟨h,continued,curse⟩

/-- ST I. 69.2, ad 3 What is obvious to the audience. -/
theorem plants_and_minerals_differ_as_visible_works_even_when_both_are_attached_to_earth
    (Kind : Type)
    (plant mineral : Kind)
    (attached visibleFormation visiblyDistinct named : Kind → Prop)
    (rooted : attached plant ∧ attached mineral)
    (green : visibleFormation plant ∧ visiblyDistinct plant)
    (hidden : ¬ visibleFormation mineral ∧ ¬ visiblyDistinct mineral)
    (selection : ∀ x, named x ↔ visibleFormation x ∧ visiblyDistinct x)
    : (named plant ∧ ¬ named mineral) ∧ ¬ (∀ x y, attached x → attached y → (named x ↔ named y)) := by
  have h := (selection _).2 green
  have n := fun hm => hidden.1 ((selection _).1 hm).1
  exact ⟨⟨h,n⟩,fun law => n ((law _ _ rooted.1 rooted.2).1 h)⟩

end Aquinas.Prima
