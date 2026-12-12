import Scholasticism.Aquinas.FittingnessOfIncarnation
import Scholasticism.Aquinas.CommonMoralPrinciplesExceptionalCasesAndRenewalOfJudgment
import Scholasticism.Aquinas.DilutionRenewalAndTheFiniteActionOfTheTreeOfLife

namespace Aquinas.Prima

/-- ST I. 98.1, arg. 1 Contraries and their subject. -/
theorem the_subject_of_contrary_changes_may_be_capable_of_corruption_even_when_every_actual_corruption_is_prevented
    (Body : Type)
    (first : Body)
    (admitsBirth admitsDecay decays : Body → Prop)
    (born : admitsBirth first)
    (contraries : ∀ x, admitsBirth x → admitsDecay x)
    (preserved : ¬ decays first)
    : (admitsDecay first ∧ ¬ decays first) ∧ ¬ (∀ x, admitsBirth x → decays x) := by
  exact ⟨⟨contraries _ born,preserved⟩,fun all => preserved (all _ born)⟩

/-- ST I. 98.1, arg. 2 Replacement or increase. -/
theorem the_end_of_replacing_lost_members_is_absent_from_a_population_that_can_grow_while_losing_no_one
    (original additional deaths : Nat)
    (couple : original = 2)
    (birth : 0 < additional)
    (preserved : deaths = 0)
    : original < original + additional - deaths ∧ ¬ (0 < deaths) := by omega

/-- ST I. 98.1, arg. 3 The scope of the Isidorian objection. -/
theorem the_inference_from_multiple_users_to_a_required_division_depends_on_the_risk_attached_to_their_manner_of_shared_use
    (Person Good : Type)
    (first second : Person)
    (field : Good)
    (uses : Person → Good → Prop)
    (conflict : Good → Prop)
    (distinct : first ≠ second)
    (common : uses first field ∧ uses second field)
    (peace : ¬ conflict field)
    : (∃ p q g, p ≠ q ∧ uses p g ∧ uses q g ∧ ¬ conflict g) ∧ ¬ (∀ p q g, p ≠ q → uses p g → uses q g → conflict g) := by
  exact ⟨⟨first,second,field,distinct,common.1,common.2,peace⟩,fun h => peace (h _ _ _ distinct common.1 common.2)⟩

/-- ST I. 98.1, s. c. The arithmetic of the blessing. -/
theorem fulfilling_the_blessing_from_two_first_parents_requires_new_births_if_there_is_no_other_source_of_increase
    (births target : Nat)
    (filling : 2 < target)
    (fulfillment : target ≤ 2 + births)
    : 0 < births ∧ 2 < 2 + births := by omega

/-- ST I. 98.1, co. Would the good require the fall?. -/
theorem making_sin_necessary_for_every_instance_of_human_multiplication_would_make_it_necessary_even_for_the_good_commanded_before_sin
    (Course : Type)
    (upright : Course)
    (sins fulfills increases : Course → Prop)
    (openCourse : ¬ sins upright ∧ fulfills upright)
    (scope : ∀ c, fulfills c → increases c)
    : increases upright ∧ ¬ (∀ c, increases c → sins c) := by
  have h := scope _ openCourse.2
  exact ⟨h,fun all => openCourse.1 (all _ h)⟩

/-- ST I. 98.1, co. Species and person. -/
theorem the_same_human_generation_serves_bodily_propagation_and_the_creators_intention_for_the_individual_person
    (State : Type)
    (first : State)
    (bodilyGeneration intendsPersons intendsMore institution : State → Prop)
    (bodily : bodilyGeneration first)
    (persons : intendsPersons first)
    (endOfAct : ∀ s, intendsPersons s → intendsMore s)
    (means : ∀ s, intendsMore s → institution s)
    : (bodilyGeneration first ∧ institution first) ∧ intendsMore first := by
  have h := the_end_of_human_multiplication_supports_generation_before_sin State first intendsMore institution intendsPersons persons endOfAct means
  exact ⟨⟨bodily,h⟩,endOfAct _ persons⟩

/-- ST I. 98.1, co. Multiplication and the remedial Incarnation. -/
theorem cajetans_reply_distinguishes_a_good_presupposing_a_fault_as_its_remedy_from_a_good_attainable_while_innocence_lasts
    (Course : Type)
    (upright : Course)
    (sins fulfills increases : Course → Prop)
    (openCourse : ¬ sins upright ∧ fulfills upright)
    (scope : ∀ c, fulfills c → increases c)
    : (∃ remedy : Bool → Prop, remedy true ∧ ¬ remedy false) ∧ (increases upright ∧ ¬ (∀ c, increases c → sins c)) := by
  obtain ⟨i,_,fallen,unfallen,_⟩ := Aquinas.Incarnation.the_decreed_remedy_and_absolute_power
  exact ⟨⟨i false,fallen,unfallen⟩,making_sin_necessary_for_every_instance_of_human_multiplication_would_make_it_necessary_even_for_the_good_commanded_before_sin Course upright sins fulfills increases openCourse scope⟩

/-- ST I. 98.1, co. The measure and the kind of good. -/
theorem adding_a_person_increases_the_number_of_instances_of_a_good_that_is_already_present_without_adding_a_new_kind_of_good
    (Person Kind : Type)
    (first second child : Person)
    (kind : Person → Kind)
    (two : first ≠ second)
    (additional : child ≠ first ∧ child ≠ second)
    (sameKind : kind first = kind second ∧ kind child = kind first)
    : (∃ a b c, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧ kind c = kind a ∧ kind a = kind b) ∧ ¬ (∀ x y, kind x = kind y → x = y) := by
  exact ⟨⟨first,second,child,two,additional.1,additional.2,sameKind.2,sameKind.1⟩,fun h => two (h _ _ sameKind.1)⟩

/-- ST I. 98.1, ad 1 What protection leaves in place. -/
theorem the_preservation_of_a_naturally_dissoluble_body_leaves_in_place_the_natural_ground_of_its_generative_power
    (State : Type)
    (adam : State)
    (obedient endowed preserved dissoluble generative : State → Prop)
    (serves : obedient adam)
    (gift : endowed adam)
    (material : dissoluble adam)
    (protection : ∀ t, obedient t → endowed t → preserved t)
    (kind : ∀ t, dissoluble t → generative t)
    : (preserved adam ∧ generative adam) ∧ ¬ (∀ t, preserved t → ¬ generative t) := by
  have h := mortality_in_the_definition_of_the_human_species_is_compatible_with_the_prevention_of_death_on_a_given_course State adam obedient endowed preserved dissoluble serves gift material protection
  have g := kind _ h.1.2
  exact ⟨⟨h.1.1,g⟩,fun all => all _ h.1.1 g⟩

/-- ST I. 98.1, ad 2 Two ends of the same act. -/
theorem the_good_of_an_additional_person_is_realized_by_a_birth_even_when_the_species_is_already_preserved
    (before births deaths : Nat)
    (couple : before = 2)
    (child : 0 < births)
    (noDeaths : deaths = 0)
    : (0 < before ∧ before < before + births - deaths) ∧ ¬ (0 < deaths) := by
  have h := the_end_of_replacing_lost_members_is_absent_from_a_population_that_can_grow_while_losing_no_one before births deaths couple child noDeaths
  exact ⟨⟨by omega,h.1⟩,h.2⟩

/-- ST I. 98.1, ad 3 Joint use without discord. -/
theorem a_change_in_the_need_to_divide_possessions_can_follow_the_change_in_occasion_for_dispute
    (State : Type)
    (innocent divided : State)
    (common risk necessary : State → Prop)
    (history : common innocent ∧ ¬ common divided)
    (dispositions : ¬ risk innocent ∧ risk divided)
    (need : ∀ s, necessary s ↔ risk s)
    : (¬ necessary innocent ∧ necessary divided) ∧ ¬ (∀ s t, common s → common t) := by
  have h := Aquinas.CommonMoralPrinciplesExceptionalCasesAndRenewalOfJudgment.legal_division_of_property_challenges_common_possession_as_an_unchangeable_precept_only_if_the_original_common_condition_commanded_its_permanence innocent divided common history
  exact ⟨⟨fun n => dispositions.1 ((need _).1 n),(need _).2 dispositions.2⟩,h⟩

end Aquinas.Prima
