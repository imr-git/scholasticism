import Scholasticism.Aquinas.WhatRemainsInAnIntellectBetweenTwoActsOfUnderstanding

namespace Aquinas.Prima

/-- ST I. 79.7, arg. 1 The inference from a list of three. -/
theorem distinction_from_will_cannot_of_itself_determine_whether_the_two_intellectual_names_stand_for_one_power
    (Kind : Type)
    (memory understanding will : Kind)
    (reception : memory = understanding)
    (appetition : memory ≠ will)
    : (memory ≠ will ∧ understanding ≠ will) ∧ ¬ (memory ≠ will → memory ≠ understanding) := by
  exact ⟨⟨appetition,fun e => appetition (reception.trans e)⟩,fun h => h appetition reception⟩

/-- ST I. 79.7, arg. 2 From the sensory to the intellectual case. -/
theorem transferring_the_distinction_of_sensory_powers_requires_the_relevant_temporal_aspect_to_remain_a_formal_difference
    (Kind : Type)
    (sense thought : Kind)
    (datedAspect splits : Kind → Prop)
    (sensory : datedAspect sense ∧ splits sense)
    (distinction : ¬ datedAspect thought)
    (necessary : ∀ x, splits x → datedAspect x)
    : (splits sense ∧ ¬ splits thought) ∧ ¬ (∀ x y, splits x → splits y) := by
  have n : ¬ splits thought := fun h => distinction (necessary _ h)
  exact ⟨⟨sensory.2,n⟩,fun all => n (all _ _ sensory.2)⟩

/-- ST I. 79.7, arg. 3 Origin and equality. -/
theorem an_act_and_its_habitual_source_can_share_a_power_and_scope_while_the_derivation_between_them_is_asymmetric
    (Person Kind : Type)
    (habit exercise : Person)
    (faculty scope : Person → Kind)
    (fromState : Person → Person → Prop)
    (generation : fromState exercise habit)
    (oneWay : ∀ x, ¬ fromState x x)
    (samePower : faculty habit = faculty exercise)
    (equality : scope exercise = scope habit)
    : (exercise ≠ habit ∧ scope exercise = scope habit ∧ faculty exercise = faculty habit) ∧ ¬ (∀ x y, fromState x y → faculty x ≠ faculty y) := by
  have d : exercise ≠ habit := fun h => oneWay habit (h ▸ generation)
  exact ⟨⟨d,equality,samePower.symm⟩,fun all => all _ _ generation samePower.symm⟩

/-- ST I. 79.7, s. c. The intellect as the place of forms. -/
theorem a_receptive_intellect_that_is_already_the_store_of_forms_can_exercise_the_office_assigned_to_intellectual_memory
    (Person Kind : Type)
    (intellect : Person)
    (form : Kind)
    (keeps : Person → Kind → Prop)
    (attended : Kind → Prop)
    (store : Person → Prop)
    (retained : keeps intellect form ∧ ¬ attended form)
    (office : ∀ p, (∃ x, keeps p x ∧ ¬ attended x) → store p)
    : store intellect ∧ (∃ p, p = intellect ∧ store p) := by
  have h := office intellect ⟨form,retained⟩
  exact ⟨h,⟨_,rfl,h⟩⟩

/-- ST I. 79.7, co. The rule of formal objects. -/
theorem a_difference_between_black_and_white_does_not_multiply_sight_when_color_is_its_proper_object
    (Person Kind : Type)
    (white black : Person)
    (color : Kind)
    (aspect faculty : Person → Kind)
    (forms : aspect white = color ∧ aspect black = color)
    (differ : white ≠ black)
    (criterion : ∀ x y, aspect x = aspect y → faculty x = faculty y)
    : (white ≠ black ∧ faculty white = faculty black) ∧ ¬ (∀ x y, x ≠ y → faculty x ≠ faculty y) := by
  exact white_and_black_have_one_formal_sensory_object_even_though_their_opposed_determinations_differ Person Kind white black color aspect faculty forms differ criterion

/-- ST I. 79.7, co. Retention and actualization. -/
theorem receiving_and_retaining_share_the_passive_mode_while_actualizing_the_object_marks_the_agent_intellect
    (Person Kind : Type)
    (memory reception agent : Person)
    (being passive active : Kind)
    (formalObject mode : Person → Kind)
    (same : formalObject memory = being ∧ formalObject reception = being)
    (receptive : mode memory = passive ∧ mode reception = passive)
    (productive : mode agent = active)
    (opposite : active ≠ passive)
    (criterion : ∀ x y, formalObject x = formalObject y → mode x = mode y → x = y)
    : (memory = reception ∧ agent ≠ reception) ∧ agent ≠ memory := by
  have e := retention_and_reception_belong_to_one_possible_intellect Person Kind memory reception being formalObject mode passive same receptive criterion
  have d : agent ≠ reception := fun h => opposite (productive.symm.trans ((congrArg mode h).trans receptive.2))
  exact ⟨⟨e,d⟩,fun h => d (h.trans e)⟩

/-- ST I. 79.7, ad 1 Peter Lombard on three powers of one mind. -/
theorem the_masters_three_relative_powers_can_share_one_mind_while_remaining_distinct_in_the_respects_he_names
    (Person Kind : Type)
    (memory intellect will : Person)
    (mind : Kind)
    (bearer role : Person → Kind)
    (one : bearer memory = mind)
    (two : bearer intellect = mind)
    (three : bearer will = mind)
    (mi : role memory ≠ role intellect)
    (mw : role memory ≠ role will)
    (iw : role intellect ≠ role will)
    : (bearer memory = bearer intellect ∧ bearer intellect = bearer will) ∧ (memory ≠ intellect ∧ memory ≠ will ∧ intellect ≠ will) := by
  have h := Lombard.three_relative_descriptions_of_one_mind_do_not_identify_the_powers_by_which_it_remembers_understands_and_wills memory intellect will mind bearer role one two three mi mw iw
  exact ⟨h.1,h.2.1⟩

/-- ST I. 79.7, ad 1 Augustine’s musician discussing geometry. -/
theorem habitual_knowledge_can_remain_when_attention_moves_from_music_to_geometry
    (Kind : Type)
    (music geometry : Kind)
    (knows loves attends : Kind → Prop)
    (musician : knows music ∧ loves music)
    (present : attends geometry ∧ ¬ attends music)
    : (music ≠ geometry ∧ knows music ∧ loves music ∧ attends geometry) ∧ ¬ (∀ x, knows x → attends x) := by
  exact ⟨⟨fun e => present.2 (e ▸ present.1),musician.1,musician.2,present.1⟩,fun all => present.2 (all _ musician.1)⟩

/-- ST I. 79.7, ad 1 A retained parent, a present word and uniting love. -/
theorem forming_the_current_mental_word_and_loving_it_require_more_than_the_habitual_availability_of_its_source
    (Person Kind : Type)
    (resting considering : Person)
    (content : Kind)
    (retained thinks word : Person → Kind → Prop)
    (joins : Person → Kind → Prop)
    (habitual : retained resting content ∧ retained considering content)
    (silence : ¬ thinks resting content)
    (exercise : thinks considering content)
    (formed : ∀ p k, word p k ↔ retained p k ∧ thinks p k)
    (love : ∀ p k, word p k → joins p k)
    : (retained resting content ∧ ¬ word resting content) ∧ (word considering content ∧ joins considering content) := by
  have w := (formed _ _).2 ⟨habitual.2,exercise⟩
  exact ⟨⟨habitual.1,fun h => silence ((formed _ _).1 h).2⟩,w,love _ _ w⟩

/-- ST I. 79.7, ad 2 The date of what is retained. -/
theorem two_intellectual_acts_at_different_times_can_reach_the_same_undated_nature_without_demanding_two_receptive_powers
    (Person Kind : Type)
    (yesterday today : Person)
    (nature : Kind)
    (timeOf : Person → Nat)
    (objectOf faculty : Person → Kind)
    (reflectsOn : Person → Person → Prop)
    (essentiallyAt : Kind → Nat → Prop)
    (earlier : timeOf yesterday < timeOf today)
    (common : objectOf yesterday = nature ∧ objectOf today = nature)
    (reflection : reflectsOn today yesterday)
    (formal : ∀ k n, essentiallyAt k n → (∀ p, objectOf p = k → timeOf p = n))
    (specification : ∀ a b, objectOf a = objectOf b → faculty a = faculty b)
    : (yesterday ≠ today ∧ faculty yesterday = faculty today) ∧ ¬ essentiallyAt nature (timeOf yesterday) := by
  have h := remembering_ones_earlier_act_of_understanding_does_not_make_the_nature_understood_essentially_past Person Kind yesterday today nature timeOf objectOf reflectsOn essentiallyAt earlier common reflection formal
  exact ⟨⟨h.1.2.2,specification _ _ h.1.2.1⟩,h.2⟩

/-- ST I. 79.7, ad 3 How the act equals the habit. -/
theorem a_present_understanding_can_equal_in_content_what_is_retained_and_arise_from_it_in_the_same_intellectual_power
    (Person Kind : Type)
    (habit act : Person)
    (power content : Person → Kind)
    (exercises : Person → Person → Prop)
    (derivation : exercises act habit)
    (order : ∀ x, ¬ exercises x x)
    (manifestation : ∀ a h, exercises a h → content a = content h ∧ power a = power h)
    : (content act = content habit ∧ power act = power habit ∧ act ≠ habit) ∧ ¬ (∀ a h, exercises a h → power a ≠ power h) := by
  have h := manifestation _ _ derivation
  have d : act ≠ habit := fun e => order habit (e ▸ derivation)
  exact ⟨⟨h.1,h.2,d⟩,fun all => all _ _ derivation h.2⟩

end Aquinas.Prima
