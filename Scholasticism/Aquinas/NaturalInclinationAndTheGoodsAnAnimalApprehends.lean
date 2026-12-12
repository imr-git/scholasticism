import Scholasticism.Aquinas.ConscienceAsTestimonyDirectionAndJudgmentAfterAnAct

namespace Aquinas.Prima

/-- ST I. 80.1, arg. 1 The good sought by all. -/
theorem the_universality_of_an_end_does_not_identify_how_a_living_knower_and_an_inanimate_thing_are_directed_to_it
    (Person : Type)
    (fire animal : Person)
    (inclined knowsObject : Person → Prop)
    (natural : inclined fire ∧ ¬ knowsObject fire)
    (apprehensive : inclined animal ∧ knowsObject animal)
    : (inclined fire ∧ inclined animal ∧ fire ≠ animal) ∧ ¬ (∀ p, inclined p → knowsObject p) := by
  exact ⟨⟨natural.1,apprehensive.1,fun e => natural.2 (e ▸ apprehensive.2)⟩,fun all => natural.2 (all _ natural.1)⟩

/-- ST I. 80.1, arg. 2 What an animal knows and desires. -/
theorem the_inference_from_one_thing_known_and_desired_to_one_power_needs_identity_to_follow_the_material_object_alone
    (Person Kind : Type)
    (knowing wanting : Person)
    (fruit : Kind)
    (material aspect : Person → Kind)
    (object : material knowing = fruit ∧ material wanting = fruit)
    (different : aspect knowing ≠ aspect wanting)
    : (material knowing = material wanting ∧ knowing ≠ wanting) ∧ ¬ (∀ p q, material p = material q → aspect p = aspect q) := by
  exact knowing_a_thing_and_desiring_it_can_share_their_material_object_with_different_formal_aspects Person Kind knowing wanting fruit material aspect object different

/-- ST I. 80.1, arg. 3 Every power and its own good. -/
theorem each_facultys_orientation_to_its_own_object_leaves_open_a_desire_for_the_good_of_the_animal_as_a_whole
    (Person Kind : Type)
    (sight hearing : Person)
    (remedy : Kind)
    (fits : Person → Kind → Prop)
    (benefits : Kind → Prop)
    (whole : benefits remedy)
    (special : ¬ fits sight remedy ∧ ¬ fits hearing remedy)
    : (∃ k, benefits k ∧ ¬ fits sight k ∧ ¬ fits hearing k) ∧ ¬ (∀ k, benefits k → fits sight k ∨ fits hearing k) := by
  exact ⟨⟨_,whole,special⟩,fun all => (all _ whole).elim special.1 special.2⟩

/-- ST I. 80.1, s. c. Aristotle and John of Damascus. -/
theorem the_common_presence_of_cognition_and_desire_among_sensing_animals_does_not_identify_the_office_of_each
    (Person Kind : Type)
    (sense appetite : Person)
    (learns tends : Person → Kind → Prop)
    (pleasant : Kind)
    (sensory : learns sense pleasant)
    (attraction : tends appetite pleasant)
    (roles : ¬ tends sense pleasant)
    : (learns sense pleasant ∧ tends appetite pleasant ∧ sense ≠ appetite) ∧ (∃ k, learns sense k ∧ tends appetite k) := by
  exact ⟨⟨sensory,attraction,fun e => roles (e ▸ attraction)⟩,⟨_,sensory,attraction⟩⟩

/-- ST I. 80.1, co. Two ways of possessing forms. -/
theorem one_natural_form_can_fix_an_inclination_while_a_knower_receives_forms_of_things_distinct_from_itself
    (Person Kind : Type)
    (knower : Person)
    (own other : Kind)
    (nature : Person → Kind)
    (receives : Person → Kind → Prop)
    (proper : nature knower = own)
    (encountered : receives knower other)
    (different : own ≠ other)
    : (receives knower other ∧ nature knower ≠ other) ∧ ¬ (∀ p k, receives p k → nature p = k) := by
  have d : nature knower ≠ other := fun h => different (proper.symm.trans h)
  exact ⟨⟨encountered,d⟩,fun all => d (all _ _ encountered)⟩

/-- ST I. 80.1, co. The soul in a way all things. -/
theorem the_knowers_reception_of_forms_and_the_divine_preexistence_of_exemplars_are_different_relations_to_one_created_thing
    (Person Kind : Type)
    (human god : Person)
    (tree : Kind)
    (receives grounds : Person → Kind → Prop)
    (representation : receives human tree)
    (exemplar : grounds god tree)
    (created : ¬ grounds human tree)
    : (receives human tree ∧ grounds god tree ∧ human ≠ god) ∧ ¬ (∀ p k, receives p k → grounds p k) := by
  exact ⟨⟨representation,exemplar,fun e => created (e ▸ exemplar)⟩,fun all => created (all _ _ representation)⟩

/-- ST I. 80.1, co. From an apprehended form to appetite. -/
theorem the_apprehended_good_can_extend_an_animals_desire_beyond_the_natural_direction_of_its_nonknowing_powers
    (Person Kind : Type)
    (animal : Person)
    (food : Kind)
    (presentedAsDesirable fixed desired : Person → Kind → Prop)
    (appetite : Person → Prop)
    (sensed : presentedAsDesirable animal food)
    (beyond : ¬ fixed animal food)
    (inclination : ∀ p k, presentedAsDesirable p k → desired p k)
    (faculty : ∀ p, (∃ k, desired p k ∧ ¬ fixed p k) → appetite p)
    : appetite animal ∧ ¬ (∀ k, desired animal k → fixed animal k) := by
  have h := apprehended_forms_ground_appetite_beyond_natural_inclination Person Kind animal food presentedAsDesirable fixed desired sensed beyond inclination
  exact ⟨faculty _ h,fun all => beyond (all _ (inclination _ _ sensed))⟩

/-- ST I. 80.1, ad 1 Appetite beyond its common mode. -/
theorem a_feature_common_to_knowers_and_nonknowers_can_take_a_mode_specific_to_knowers
    (Person : Type)
    (animal fire : Person)
    (tends knows seeksAsKnown : Person → Prop)
    (animalCase : tends animal ∧ seeksAsKnown animal)
    (fireCase : tends fire ∧ ¬ knows fire)
    (condition : ∀ p, seeksAsKnown p → knows p)
    : (knows animal ∧ ¬ seeksAsKnown fire) ∧ ¬ (∀ p, tends p → seeksAsKnown p) := by
  have n : ¬ seeksAsKnown fire := fun h => fireCase.2 (condition _ h)
  exact ⟨⟨condition _ animalCase.2,n⟩,fun all => n (all _ fireCase.1)⟩

/-- ST I. 80.1, ad 2 What counts as a difference of object. -/
theorem one_material_subject_can_ground_two_formally_distinct_acts_under_its_intelligibility_and_its_suitability
    (Person Kind : Type)
    (knowing desiring : Person)
    (object : Kind)
    (material aspect faculty : Person → Kind)
    (one : material knowing = object ∧ material desiring = object)
    (two : aspect knowing ≠ aspect desiring)
    (allocation : ∀ a b, faculty a = faculty b → aspect a = aspect b)
    : material knowing = material desiring ∧ faculty knowing ≠ faculty desiring := by
  exact ⟨one.1.trans one.2.symm,fun h => two (allocation _ _ h)⟩

/-- ST I. 80.1, ad 3 Hearing, sight and the good of the animal. -/
theorem an_object_can_be_desired_for_the_whole_animal_even_if_one_sensory_faculty_would_prefer_another_object
    (Kind : Type)
    (medicine : Kind)
    (suitsSense suitsAnimal desired : Kind → Prop)
    (sensory : ¬ suitsSense medicine)
    (benefit : suitsAnimal medicine)
    (choice : ∀ x, suitsAnimal x → desired x)
    : (desired medicine ∧ ¬ suitsSense medicine) ∧ ¬ (∀ x, desired x → suitsSense x) := by
  have d := choice _ benefit
  exact ⟨⟨d,sensory⟩,fun all => sensory (all _ d)⟩

end Aquinas.Prima
