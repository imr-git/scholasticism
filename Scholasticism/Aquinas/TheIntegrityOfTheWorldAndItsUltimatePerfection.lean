import Scholasticism.Aquinas.TheSixthDayTheLanguageOfAnimalLifeAndTheBlessingOfIncrease

namespace Aquinas.Prima

/-- ST I. 73.1, arg. 1 Fullness of time, the cross, and the end of the age. -/
theorem three_distinct_later_uses_of_completion_defeat_a_uniqueness_rule_for_the_time_of_all_divine_completion
    (Kind : Type)
    (incarnation cross endOfAge : Kind)
    (completed : Kind → Prop)
    (time : Kind → Nat)
    (texts : completed incarnation ∧ completed cross ∧ completed endOfAge)
    (order : time incarnation < time cross ∧ time cross < time endOfAge)
    : (time incarnation < time endOfAge ∧ completed cross) ∧ ¬ (∀ x y, completed x → completed y → time x = time y) := by
  have later := Nat.lt_trans order.1 order.2
  exact ⟨⟨later,texts.2.1⟩,fun all => (Nat.ne_of_lt later) (all _ _ texts.1 texts.2.2)⟩

/-- ST I. 73.1, arg. 2 Completion and inactivity. -/
theorem the_absence_of_new_making_excludes_completion_if_every_completion_requires_new_making_on_that_day
    (Kind : Type)
    (seventh : Kind)
    (completes institutes : Kind → Prop)
    (rest : ¬ institutes seventh)
    (bridge : ∀ d, completes d → institutes d)
    : ¬ completes seventh ∧ (completes seventh → ¬ (∀ d, completes d → institutes d)) := by
  exact ⟨fun h => rest (bridge _ h),fun h all => rest (all _ h)⟩

/-- ST I. 73.1, arg. 3 Later individuals, miracles, and glory. -/
theorem a_later_item_can_disprove_initial_completeness_only_if_the_item_itself_was_already_due_in_the_initial_whole
    (Kind : Type)
    (later : Kind)
    (dueInitially alreadyPresent : Kind → Prop)
    (initiallyComplete : Prop)
    (addition : ¬ alreadyPresent later)
    (integrity : initiallyComplete → (∀ x, dueInitially x → alreadyPresent x))
    : (dueInitially later → ¬ initiallyComplete) ∧ (initiallyComplete → ¬ dueInitially later) := by
  exact ⟨fun due h => addition (integrity h _ due),fun h due => addition (integrity h _ due)⟩

/-- ST I. 73.1, s. c. The biblical datum and its two readings. -/
theorem the_hebrew_and_greek_witnesses_to_genesis_agree_on_the_day_of_rest_while_their_numbers_for_completion_differ
    (Person Kind : Type)
    (greek hebrew : Person)
    (sixth seventh : Kind)
    (completes rests : Person → Kind)
    (different : sixth ≠ seventh)
    (sixthText : completes greek = sixth)
    (seventhText : completes hebrew = seventh)
    (cessation : rests greek = seventh ∧ rests hebrew = seventh)
    : (rests greek = rests hebrew ∧ completes greek ≠ completes hebrew) ∧ ¬ (∀ w, completes w = rests w) := by
  have h := Lombard.the_two_readings_of_genesis_change_the_day_named_for_completion_while_leaving_the_day_of_rest_fixed greek hebrew sixth seventh completes rests different sixthText seventhText cessation
  exact ⟨h.1,fun all => h.2.1.2 (all _)⟩

/-- ST I. 73.1, co. First and final perfection. -/
theorem substantial_integrity_can_be_present_before_the_beatitude_of_the_saints_is_attained
    (Person Kind : Type)
    (cosmos : Person)
    (first endOfAge : Kind)
    (allParts firstPerfection : Person → Prop)
    (finalBeatitude : Person → Kind → Prop)
    (future : Kind → Prop)
    (integrity : allParts cosmos)
    (substance : ∀ x, allParts x → firstPerfection x)
    (endState : finalBeatitude cosmos endOfAge)
    (temporal : ∀ x t, finalBeatitude x t → future t)
    (original : ¬ future first)
    : (firstPerfection cosmos ∧ future endOfAge ∧ first ≠ endOfAge) ∧ ¬ finalBeatitude cosmos first := by
  have h := substantial_integrity_precedes_the_final_operation Person Kind cosmos endOfAge allParts firstPerfection finalBeatitude future integrity substance endState temporal
  exact ⟨⟨h.1,h.2,fun e => original (e.symm ▸ h.2)⟩,fun beat => original (temporal _ _ beat)⟩

/-- ST I. 73.1, co. Two senses of an end. -/
theorem the_harpists_end_and_the_builders_end_exemplify_an_operation_and_a_product_of_operation
    (Kind : Type)
    (playing building house : Kind)
    (endOf : Kind → Kind)
    (produces : Kind → Kind → Prop)
    (music : endOf playing = playing)
    (art : endOf building = house ∧ produces building house)
    (product : building ≠ house)
    : (endOf playing = playing ∧ produces building (endOf building)) ∧ ¬ (∀ w, endOf w = w) := by
  have h : produces building (endOf building) := art.1.symm ▸ art.2
  exact ⟨⟨music,h⟩,fun all => product ((all building).symm.trans art.1)⟩

/-- ST I. 73.1, ad 1 From initial nature to final glory. -/
theorem causal_priority_of_nature_and_grace_allows_three_distinct_consummations_of_nature_grace_and_glory
    (nature grace glory : Nat)
    (fulfilled : Nat → Prop)
    (order : nature < grace ∧ grace < glory)
    (finalState : fulfilled glory)
    (ultimate : ∀ t, fulfilled t → glory ≤ t)
    : (nature < glory ∧ grace < glory) ∧ ¬ fulfilled nature ∧ ¬ fulfilled grace := by
  have whole := Nat.lt_trans order.1 order.2
  exact ⟨⟨whole,order.2⟩,fun h => (Nat.not_le_of_lt whole) (ultimate _ h),fun h => (Nat.not_le_of_lt order.2) (ultimate _ h)⟩

/-- ST I. 73.1, ad 2 How both translations can stand. -/
theorem the_sixth_and_seventh_day_can_mark_distinct_completions_when_integrity_precedes_the_operation_of_the_parts
    (Person Kind : Type)
    (blessing governance : Person)
    (dedicates onSeventh institutes operates : Person → Prop)
    (part completeBySixth : Kind → Prop)
    (sanctify : dedicates blessing)
    (dedication : ∀ w, dedicates w → onSeventh w)
    (rest : ∀ w, onSeventh w → ¬ institutes w)
    (integrity : ∀ k, part k → completeBySixth k)
    (operation : onSeventh governance ∧ operates governance)
    : (∀ k, part k → completeBySixth k) ∧ (∃ w, dedicates w ∧ onSeventh w ∧ ¬ institutes w) ∧ (operates governance ∧ ¬ institutes governance) := by
  have h := Lombard.the_seventh_day_reading_can_include_a_blessing_of_what_was_already_complete_in_its_kinds_on_the_sixth blessing dedicates onSeventh institutes part completeBySixth sanctify dedication rest integrity
  exact ⟨h.1,h.2.1,operation.2,rest _ operation.1⟩

/-- ST I. 73.1, ad 2 The alternative from the end of a motion. -/
theorem cessation_makes_the_last_actual_step_recognizable_without_implying_that_no_further_step_was_possible
    (step possibleLimit : Nat)
    (actual : Nat → Prop)
    (capacity : step < possibleLimit)
    (atEnd : actual step)
    (ceased : ∀ n, actual n → n ≤ step)
    : (actual step ∧ ¬ actual possibleLimit) ∧ step ≠ possibleLimit := by
  exact ⟨⟨atEnd,fun h => (Nat.not_le_of_lt capacity) (ceased _ h)⟩,Nat.ne_of_lt capacity⟩

/-- ST I. 73.1, ad 3 Three kinds of antecedent. -/
theorem material_causal_and_exemplary_precedence_are_sufficient_in_different_ways_without_requiring_numerical_preexistence
    (Kind : Type)
    (eve offspring soul : Kind)
    (earlierSame material causal exemplar : Kind → Prop)
    (rib : material eve)
    (parents : causal offspring)
    (likeness : exemplar soul ∧ ¬ earlierSame soul)
    : (material eve ∧ causal offspring ∧ exemplar soul) ∧ ¬ (∀ x, (material x ∨ causal x ∨ exemplar x) → earlierSame x) := by
  exact ⟨⟨rib,parents,likeness.1⟩,fun all => likeness.2 (all _ (Or.inr (Or.inr likeness.1)))⟩

/-- ST I. 73.1, ad 3 Likeness and unprecedented works. -/
theorem the_human_likeness_of_the_incarnation_and_the_prior_angelic_or_celestial_likeness_of_glory_leave_the_later_realization_new
    (Kind : Type)
    (incarnation glory : Kind)
    (alreadyRealized likeness : Kind → Prop)
    (humanity : likeness incarnation)
    (exemplars : likeness glory ∧ ¬ alreadyRealized glory)
    : (likeness incarnation ∧ likeness glory) ∧ ¬ (∀ x, likeness x → alreadyRealized x) := by
  exact ⟨⟨humanity,exemplars.1⟩,fun all => exemplars.2 (all _ exemplars.1)⟩

end Aquinas.Prima
