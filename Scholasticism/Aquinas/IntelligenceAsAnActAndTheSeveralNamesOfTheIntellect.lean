import Scholasticism.Aquinas.OneReasonInTheDiscoveryOfStandardsAndTheJudgmentOfChangingThings

namespace Aquinas.Prima

/-- ST I. 79.10, arg. 1 An ascent with more than one kind of distinction. -/
theorem the_distinction_of_sense_and_imagination_in_a_list_does_not_force_each_other_pair_to_designate_two_powers
    (Person Kind : Type)
    (sense imagination intellect intelligence : Person)
    (power : Person → Kind)
    (earlier : power sense ≠ power imagination)
    (later : intellect ≠ intelligence ∧ power intellect = power intelligence)
    : (sense ≠ imagination ∧ intellect ≠ intelligence) ∧ ¬ (∀ x y, x ≠ y → power x ≠ power y) := by
  exact ⟨⟨fun e => earlier (congrArg power e),later.1⟩,fun all => all _ _ later.1 later.2⟩

/-- ST I. 79.10, arg. 2 The human whom Boethius considers. -/
theorem four_ways_of_knowing_one_human_subject_do_not_make_all_four_ways_operations_of_that_subject
    (Person Kind : Type)
    (person : Person)
    (reason intelligence : Kind)
    (knowsAs : Kind → Person → Prop)
    (belongingTo : Kind → Person → Prop)
    (objectOfBoth : knowsAs reason person ∧ knowsAs intelligence person)
    (humanMode : belongingTo reason person)
    (divineMode : ¬ belongingTo intelligence person)
    : (knowsAs reason person ∧ knowsAs intelligence person ∧ reason ≠ intelligence) ∧ ¬ (∀ k x, knowsAs k x → belongingTo k x) := by
  exact ⟨⟨objectOfBoth.1,objectOfBoth.2,fun e => divineMode (e ▸ humanMode)⟩,fun all => divineMode (all _ _ objectOfBoth.2)⟩

/-- ST I. 79.10, arg. 3 John’s ordered acts of thought. -/
theorem the_first_movement_of_thinking_and_the_resulting_inner_discourse_can_differ_while_they_belong_to_one_intellect
    (Person Kind : Type)
    (first inward spoken : Person)
    (source : Person → Kind)
    (precedes : Person → Person → Prop)
    (chain : precedes first inward ∧ precedes inward spoken)
    (order : ∀ p, ¬ precedes p p)
    (one : source first = source inward)
    : (first ≠ inward ∧ inward ≠ spoken) ∧ ¬ (∀ x y, precedes x y → source x ≠ source y) := by
  exact ⟨⟨fun e => order inward (e ▸ chain.1),fun e => order spoken (e ▸ chain.2)⟩,fun all => all _ _ chain.1 one⟩

/-- ST I. 79.10, s. c. The understanding of indivisibles. -/
theorem a_simple_act_of_apprehension_can_be_an_act_of_intellect_without_the_combination_in_which_a_false_assertion_occurs
    (Kind : Type)
    (simple : Kind)
    (intellectual combines falseAssertion : Kind → Prop)
    (apprehended : intellectual simple)
    (undivided : ¬ combines simple)
    (falsehood : ∀ a, falseAssertion a → combines a)
    : (intellectual simple ∧ ¬ falseAssertion simple) ∧ ¬ (∀ a, intellectual a → combines a) := by
  exact ⟨⟨apprehended,fun h => undivided (falsehood _ h)⟩,fun all => undivided (all _ apprehended)⟩

/-- ST I. 79.10, co. Intelligence as an exercise. -/
theorem an_act_can_belong_to_an_intellectual_power_even_where_that_power_exists_without_that_act
    (Person Kind : Type)
    (thinker : Person)
    (before now : Kind)
    (hasPower understands : Person → Kind → Prop)
    (faculty : hasPower thinker before ∧ hasPower thinker now)
    (idle : ¬ understands thinker before)
    (act : understands thinker now)
    : (hasPower thinker before ∧ ¬ understands thinker before ∧ understands thinker now) ∧ ¬ (∀ p t, hasPower p t → understands p t) := by
  exact ⟨⟨faculty.1,idle,act⟩,fun all => idle (all _ _ faculty.1)⟩

/-- ST I. 79.10, co. The titles of separate minds. -/
theorem the_name_intelligence_applied_to_a_separate_substance_does_not_turn_its_act_into_a_second_faculty
    (Person Kind : Type)
    (angel : Person)
    (understanding : Kind)
    (titled : Person → Prop)
    (acts : Person → Kind → Prop)
    (namesActivity : Kind → Prop)
    (act : acts angel understanding)
    (usage : namesActivity understanding)
    (transfer : ∀ x k, acts x k → namesActivity k → titled x)
    : titled angel ∧ (∃ k, namesActivity k ∧ acts angel k) := by
  exact ⟨transfer _ _ act usage,⟨_,usage,act⟩⟩

/-- ST I. 79.10, co. Four descriptions and two powers. -/
theorem three_names_for_the_recipient_and_one_for_its_actualizer_can_distinguish_four_descriptions_without_four_powers
    (Person Kind : Type)
    (potential trained considering : Person)
    (faculty : Person → Kind)
    (recipient agent : Kind)
    (secondAct : Person → Prop)
    (first : faculty potential = recipient)
    (habit : faculty trained = recipient)
    (exercise : faculty considering = recipient)
    (inAct : secondAct considering)
    (capacity : ¬ secondAct potential)
    (activePower : agent ≠ recipient)
    : (faculty potential = faculty trained ∧ faculty trained = faculty considering ∧ potential ≠ considering) ∧ agent ≠ faculty considering := by
  have h := one_possible_intellect_is_named_at_several_stages Person Kind potential trained considering faculty recipient secondAct first habit exercise inAct capacity
  exact ⟨h,fun e => activePower (e.trans exercise)⟩

/-- ST I. 79.10, ad 1 A conditional reading of the list. -/
theorem taking_intelligence_for_an_act_explains_its_place_after_intellect_even_while_its_power_is_the_same

    : (isAbleToResume79 .habitual ∧ ¬ isConsidering79 .habitual) ∧ (isAbleToResume79 .considering ∧ isConsidering79 .considering) ∧ ¬ (∀ s, isAbleToResume79 s → isConsidering79 s) := by
  have h := the_acquired_middle_state_retains_the_form_and_can_resume_consideration_without_itself_being_current_consideration
  exact ⟨⟨h.1.2.1,h.1.2.2⟩,⟨True.intro,h.2.2.1⟩,fun all => h.1.2.2 (all .habitual h.1.2.1)⟩

/-- ST I. 79.10, ad 2 What Boethius reserves to the divine. -/
theorem a_humans_simple_apprehension_of_one_truth_and_gods_understanding_of_all_without_inquiry_have_different_scope
    (Person Kind : Type)
    (human god : Person)
    (principle conclusion : Kind)
    (directly : Person → Kind → Prop)
    (initial : directly human principle)
    (learnt : ¬ directly human conclusion)
    (divinity : ∀ k, directly god k)
    : ((∃ k, directly human k) ∧ ¬ (∀ k, directly human k)) ∧ (human ≠ god ∧ directly god conclusion) := by
  exact ⟨⟨⟨_,initial⟩,fun all => learnt (all _)⟩,fun e => learnt (e ▸ divinity conclusion),divinity conclusion⟩

/-- ST I. 79.10, ad 3 From understanding to speech. -/
theorem an_inward_discourse_made_ready_for_communication_adds_an_end_to_the_examined_thought_before_any_outward_utterance
    (Kind : Type)
    (matter : Kind)
    (settled aimsToTell arranged uttered : Kind → Prop)
    (knowledge : settled matter)
    (communication : aimsToTell matter)
    (formation : ∀ x, settled x → aimsToTell x → arranged x)
    (silence : ¬ uttered matter)
    : (arranged matter ∧ ¬ uttered matter) ∧ ¬ (∀ x, arranged x → uttered x) := by
  have h := formation _ knowledge communication
  exact ⟨⟨h,silence⟩,fun all => silence (all _ h)⟩

end Aquinas.Prima
