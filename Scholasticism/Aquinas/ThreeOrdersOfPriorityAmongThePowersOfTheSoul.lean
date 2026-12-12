import Scholasticism.Aquinas.TheProperObjectOfAPowerAndTheSeveralAspectsOfOneThing

namespace Aquinas.Prima

/-- ST I. 77.4, arg. 1 The branches of a division. -/
theorem belonging_to_one_division_would_exclude_priority_only_if_all_its_branches_were_coequal_in_every_respect
    (Kind : Type)
    (hearing sight : Kind)
    (branch : Kind → Prop)
    (earlier : Kind → Kind → Prop)
    (division : branch hearing ∧ branch sight)
    (coequal : ∀ x y, branch x → branch y → ¬ earlier x y)
    : ¬ earlier hearing sight ∧ ¬ earlier sight hearing := by
  exact ⟨coequal _ _ division.1 division.2,coequal _ _ division.2 division.1⟩

/-- ST I. 77.4, arg. 2 The one soul and the disparate objects. -/
theorem one_bearer_and_disparate_objects_would_exclude_an_order_only_if_those_were_the_only_sources_of_priority
    (Person Kind : Type)
    (sight hearing : Person)
    (bearer obj : Person → Kind)
    (precedes : Kind → Kind → Prop)
    (ranked : Person → Person → Prop)
    (one : bearer sight = bearer hearing)
    (apart : ¬ precedes (obj sight) (obj hearing))
    (origins : ∀ p q, ranked p q → bearer p ≠ bearer q ∨ precedes (obj p) (obj q))
    : ¬ ranked sight hearing ∧ ¬ (∃ r, r = hearing ∧ ranked sight r) := by
  have n := fun h => (origins _ _ h).elim (fun d => d one) apart
  exact ⟨n,fun ⟨r,e,h⟩ => n (e ▸ h)⟩

/-- ST I. 77.4, arg. 3 Seeing in silence and hearing in darkness. -/
theorem independent_exercises_of_sight_and_hearing_exclude_mutual_necessity_of_exercise
    (Kind : Type)
    (silent dark : Kind)
    (sees hears : Kind → Prop)
    (visual : sees silent ∧ ¬ hears silent)
    (auditory : hears dark ∧ ¬ sees dark)
    : (¬ (∀ t, sees t → hears t) ∧ ¬ (∀ t, hears t → sees t)) ∧ silent ≠ dark := by
  exact ⟨⟨fun all => visual.2 (all _ visual.1),fun all => auditory.2 (all _ auditory.1)⟩,fun e => auditory.2 (e ▸ visual.1)⟩

/-- ST I. 77.4, s. c. Aristotle’s series of figures. -/
theorem the_figure_and_faculty_series_each_have_a_one_way_inclusion_as_illustrated_by_a_triangle_and_nutritive_life
    (Person Kind : Type)
    (triangle square : Person)
    (plant : Kind)
    (contains : Person → Person → Prop)
    (senses nourishes : Kind → Prop)
    (figure : contains square triangle ∧ ¬ contains triangle square)
    (animal : ∀ x, senses x → nourishes x)
    (vegetable : nourishes plant ∧ ¬ senses plant)
    : (contains square triangle ∧ square ≠ triangle) ∧ (∀ x, senses x → nourishes x) ∧ ¬ (∀ x, nourishes x → senses x) := by
  exact ⟨⟨figure.1,fun e => figure.2 (e ▸ figure.1)⟩,animal,fun all => vegetable.2 (all _ vegetable.1)⟩

/-- ST I. 77.4, co. Two sorts of dependence. -/
theorem one_intellect_and_one_sensory_power_can_reverse_their_order_when_command_is_compared_with_developmental_preparation
    (Kind : Type)
    (intellect sense : Kind)
    (directs prepares nature development : Kind → Kind → Prop)
    (command : directs intellect sense)
    (readiness : prepares sense intellect)
    (priority : ∀ x y, directs x y → nature x y)
    (sequence : ∀ x y, prepares x y → development x y)
    (asymmetry : ∀ x y, development x y → ¬ development y x)
    : (nature intellect sense ∧ development sense intellect) ∧ ¬ development intellect sense ∧ ¬ (∀ x y, nature x y → development x y) := by
  have h := generation_and_perfection_reverse_the_order_of_faculties Kind intellect sense directs prepares nature development command readiness priority sequence
  have n := asymmetry _ _ h.2
  exact ⟨h,n,fun all => n (all _ _ h.1)⟩

/-- ST I. 77.4, co. Nutrition prepares the organism for sensation. -/
theorem adding_nutritive_life_to_sensation_and_intellect_orders_all_three_in_opposite_directions
    (Kind : Type)
    (nutrition sense intellect : Kind)
    (perfection onset : Kind → Nat)
    (perfections : perfection nutrition < perfection sense ∧ perfection sense < perfection intellect)
    (beginnings : onset nutrition < onset sense ∧ onset sense < onset intellect)
    : (perfection nutrition < perfection intellect ∧ onset nutrition < onset intellect) ∧ nutrition ≠ intellect := by
  have p := Nat.lt_trans perfections.1 perfections.2
  exact ⟨⟨p,Nat.lt_trans beginnings.1 beginnings.2⟩,fun e => Nat.lt_irrefl _ (e ▸ p)⟩

/-- ST I. 77.4, co. A third order taken from the objects. -/
theorem placing_visible_audible_and_odorous_objects_in_an_order_does_not_make_hearing_a_condition_for_sight
    (Person Kind : Type)
    (visible audible odorous : Person)
    (rank : Person → Nat)
    (quiet : Kind)
    (sees hears : Kind → Prop)
    (rangeFirst : rank visible < rank audible)
    (mixture : rank audible < rank odorous)
    (caseQuiet : sees quiet ∧ ¬ hears quiet)
    : (rank visible < rank odorous ∧ rank audible < rank odorous) ∧ ¬ (∀ t, sees t → hears t) := by
  exact ⟨⟨Nat.lt_trans rangeFirst mixture,mixture⟩,fun all => caseQuiet.2 (all _ caseQuiet.1)⟩

/-- ST I. 77.4, ad 1 Simultaneous predication of a genus. -/
theorem the_common_predication_of_figure_does_not_remove_a_difference_in_the_order_of_figures
    (Kind : Type)
    (triangle quadrilateral : Kind)
    (figure : Kind → Prop)
    (sides : Kind → Nat)
    (common : figure triangle ∧ figure quadrilateral)
    (three : sides triangle = 3)
    (four : sides quadrilateral = 4)
    : (figure triangle ∧ figure quadrilateral ∧ sides triangle < sides quadrilateral) ∧ ¬ (∀ x y, figure x → figure y → sides x = sides y) := by
  have h : sides triangle < sides quadrilateral := by omega
  exact ⟨⟨common.1,common.2,h⟩,fun all => Nat.ne_of_lt h (all _ _ common.1 common.2)⟩

/-- ST I. 77.4, ad 2 The soul, its acts and their objects. -/
theorem the_same_soul_can_be_apt_for_two_ordered_acts_although_their_subject_is_one
    (Person Kind : Type)
    (soul : Person)
    (first second : Kind)
    (can : Person → Kind → Prop)
    (before : Kind → Kind → Prop)
    (apt : can soul first ∧ can soul second)
    (order : before first second)
    (strict : ∀ x, ¬ before x x)
    : (can soul first ∧ can soul second ∧ first ≠ second) ∧ ¬ (∀ p x y, can p x → can p y → ¬ before x y) := by
  exact ⟨⟨apt.1,apt.2,fun e => strict _ (e ▸ order)⟩,fun all => all _ _ _ apt.1 apt.2 order⟩

/-- ST I. 77.4, ad 3 Why the two independently exercised senses are insufficient. -/
theorem independent_exercises_in_the_object_order_do_not_invalidate_preparatory_dependence_in_another_pair_of_powers
    (Kind : Type)
    (visual : Kind)
    (sees hears thinks prepared : Kind → Prop)
    (independent : sees visual ∧ ¬ hears visual)
    (preparation : ∀ t, thinks t → prepared t)
    : (¬ (∀ t, sees t → hears t) ∧ (∀ t, thinks t → prepared t)) ∧ ¬ (∀ t, sees t → hears t ∧ prepared t) := by
  exact ⟨⟨fun all => independent.2 (all _ independent.1),preparation⟩,fun all => independent.2 (all _ independent.1).1⟩

end Aquinas.Prima
