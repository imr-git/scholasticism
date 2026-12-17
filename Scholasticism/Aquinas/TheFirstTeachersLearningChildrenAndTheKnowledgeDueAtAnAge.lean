import Scholasticism.Aquinas.ElectionPreservationAndTheFixityOfTheWill

namespace Aquinas.Prima

/-- ST I. 101.1, arg. 1 What follows from the child’s likeness to Adam. -/
theorem transmitting_what_belongs_to_the_whole_nature_does_not_transmit_the_first_teachers_individual_science
    (Person Gift : Type)
    (adam child : Person)
    (common science : Gift)
    (shares : Person → Person → Prop)
    (commonGift : Gift → Prop)
    (has : Person → Gift → Prop)
    (birth : shares child adam)
    (allHave : has adam common)
    (scope : commonGift common)
    (transfer : ∀ x y g, shares x y → commonGift g → has y g → has x g)
    (particular : has adam science ∧ ¬ has child science)
    : (has child common ∧ ¬ has child science) ∧ ¬ (∀ g, has adam g → has child g) := by
  have h := a_species_wide_gift_can_follow_a_shared_nature_even_when_a_parents_personal_characteristic_does_not Person Gift adam child common science shares commonGift has birth allHave scope transfer particular
  exact ⟨⟨h.1.1,particular.2⟩,h.2⟩

/-- ST I. 101.1, arg. 2 The privation attributed to Bede. -/
theorem absence_of_penal_ignorance_excludes_every_unknown_truth_only_if_every_truth_is_already_due
    (Truth : Type)
    (lesson : Truth)
    (knows due : Truth → Prop)
    (integrity : ∀ t, due t → knows t)
    (unfinished : ¬ knows lesson)
    : ¬ due lesson ∧ ¬ (∀ t, due t) ∧ ¬ (∀ t, knows t) := by
  have n := fun h => unfinished (integrity _ h)
  exact ⟨n,fun all => n (all _),fun all => unfinished (all _)⟩

/-- ST I. 101.1, arg. 3 The scope of practical guidance. -/
theorem knowledge_sufficient_for_the_work_of_justice_need_not_include_every_later_conclusion_of_a_science
    (Truth : Type)
    (precept laterLesson : Truth)
    (needed known : Truth → Prop)
    (rule : needed precept)
    (sufficient : ∀ t, needed t → known t)
    (future : ¬ known laterLesson)
    : known precept ∧ ¬ needed laterLesson ∧ ¬ (∀ t, known t) := by
  exact ⟨sufficient _ rule,fun h => future (sufficient _ h),fun all => future (all _)⟩

/-- ST I. 101.1, s. c. Potency and the unwritten tablet. -/
theorem aristotles_unwritten_tablet_illustrates_a_capacity_to_know_a_form_without_present_possession_of_that_form
    (Truth : Type)
    (lesson : Truth)
    (attainable initiallyKnown acquired : Truth → Prop)
    (ready : attainable lesson)
    (blank : ¬ initiallyKnown lesson)
    (later : acquired lesson)
    : (attainable lesson ∧ acquired lesson) ∧ ¬ (∀ t, attainable t → initiallyKnown t) ∧ ¬ (∀ t, acquired t → initiallyKnown t) := by
  exact ⟨⟨ready,later⟩,fun all => blank (all _ ready),fun all => blank (all _ later)⟩

/-- ST I. 101.1, co. When to follow the natural account. -/
theorem the_ordinary_sensory_route_can_supply_knowledge_later_by_instruction_or_discovery_without_supposing_a_complete_science_at_birth
    (Person : Type)
    (child : Person)
    (bySense complete awaits discovers taught learns : Person → Prop)
    (route : bySense child)
    (beginning : ∀ p, bySense p → awaits p)
    (opening : ∀ p, awaits p → ¬ complete p)
    (course : discovers child ∨ taught child)
    (paths : ∀ p, (discovers p ∨ taught p) → learns p)
    : (¬ complete child ∧ learns child) ∧ ¬ (∀ p, learns p → complete p) := by
  have n := natural_acquisition_excludes_complete_science_at_birth Person child bySense complete awaits route beginning opening
  have l := paths _ course
  exact ⟨⟨n,l⟩,fun all => n (all _ l)⟩

/-- ST I. 101.1, ad 1 Knowledge presupposed by a teaching office. -/
theorem what_the_first_teacher_needs_to_know_before_instruction_is_not_yet_owed_to_a_pupil_who_can_learn_it_from_him
    (Fact : Type)
    (lesson : Fact)
    (teachable assigned initiallyKnows childKnowsAtBirth childLearns : Fact → Prop)
    (rangeOfOffice : ∀ f, teachable f → assigned f)
    (equipped : ∀ f, assigned f → initiallyKnows f)
    (exampleLesson : teachable lesson)
    (pupil : ¬ childKnowsAtBirth lesson ∧ childLearns lesson)
    : (initiallyKnows lesson ∧ childLearns lesson) ∧ ¬ (∀ f, initiallyKnows f → childKnowsAtBirth f) := by
  have h := the_requirement_for_a_first_teacher_follows_from_the_order_of_actual_instruction_and_has_a_determinate_range Fact teachable assigned initiallyKnows rangeOfOffice equipped
  have k := h.1 _ exampleLesson
  exact ⟨⟨k,pupil.2⟩,fun all => pupil.1 (all _ k)⟩

/-- ST I. 101.1, ad 2 Ignorance in the strict sense. -/
theorem the_knowledge_owed_to_a_child_can_change_with_age_without_any_intervening_fault_of_ignorance
    (Stage Truth : Type)
    (infant later : Stage)
    (lesson : Truth)
    (knows due penal : Stage → Truth → Prop)
    (newborn : ¬ knows infant lesson)
    (measure : ¬ due infant lesson)
    (learning : knows later lesson)
    (demand : due later lesson)
    (privation : ∀ s t, penal s t → due s t ∧ ¬ knows s t)
    : (¬ penal infant lesson ∧ ¬ penal later lesson) ∧ infant ≠ later ∧ ¬ (∀ s t, ¬ knows s t → penal s t) := by
  have h := Lombard.the_earlier_stage_can_lack_a_later_lesson_without_the_obscuration_of_knowledge_due_at_its_own_time infant later lesson knows due penal newborn measure learning demand privation
  exact ⟨h.1,h.2.1,h.2.2.2⟩

/-- ST I. 101.1, ad 2 The Dionysian comparison. -/
theorem the_holy_angels_receiving_illumination_supply_a_case_of_previous_nescience_without_a_fault
    (Stage : Type)
    (before afterStage : Stage)
    (holy knows : Stage → Prop)
    (stages : holy before ∧ holy afterStage)
    (disclosure : ¬ knows before ∧ knows afterStage)
    : before ≠ afterStage ∧ ¬ (∀ s, holy s → knows s) ∧ (∃ s, holy s ∧ knows s) := by
  exact ⟨fun e => disclosure.1 (e ▸ disclosure.2),fun all => disclosure.1 (all _ stages.1),⟨afterStage,stages.2,disclosure.2⟩⟩

/-- ST I. 101.1, ad 3 First principles and their application. -/
theorem sufficient_direction_by_first_principles_of_right_action_is_compatible_with_unlearned_conclusions_in_other_matters
    (Act Truth : Type)
    (task : Act)
    (rule other : Truth)
    (applies : Truth → Act → Prop)
    (known : Truth → Prop)
    (directed : Act → Prop)
    (principle : known rule)
    (relevant : applies rule task)
    (guidance : ∀ p a, known p → applies p a → directed a)
    (missing : ¬ known other)
    : directed task ∧ rule ≠ other ∧ ¬ (∀ t, known t) := by
  exact ⟨guidance _ _ principle relevant,fun e => missing (e ▸ principle),fun all => missing (all _)⟩

end Aquinas.Prima
