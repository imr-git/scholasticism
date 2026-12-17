import Scholasticism.Aquinas.EternalTruthAndTheTimesOfAJudgment

namespace Aquinas.Prima

/-- ST I. 16.8, arg. 1 The standard which outlasts a change in attention. -/
theorem augustines_comparison_with_a_mutable_mind_excludes_equality_with_an_unchanging_standard
    (Kind : Type)
    (mind standard : Kind)
    (varies : Kind → Prop)
    (mindChanges : varies mind)
    (holdsFixed : ¬ varies standard)
    : standard ≠ mind ∧ varies mind ∧ ¬ varies standard := ⟨fun e => holdsFixed (e ▸ mindChanges),mindChanges,holdsFixed⟩

/-- ST I. 16.8, arg. 2 What remains after each change?. -/
theorem some_truth_remaining_at_every_change_would_yield_one_unchanging_truth_only_with_an_identity_condition

    : (∀ t : Bool, ∃ s : Bool, s = t) ∧ ¬ (∃ s : Bool, ∀ t : Bool, s = t) := ⟨fun t => ⟨t,rfl⟩,fun ⟨s,h⟩ => Bool.noConfusion ((h false).symm.trans (h true))⟩

/-- ST I. 16.8, arg. 3 What the sentence was given to signify. -/
theorem fixed_sentence_meaning_secures_unvarying_truth_only_if_meaning_alone_decides_a_sentences_truth
    (Kind Person : Type)
    (earlier later : Person)
    (meaningAt : Person → Kind)
    (correctAt : Person → Prop)
    (fixed : meaningAt earlier = meaningAt later)
    (transfer : ∀ s t, meaningAt s = meaningAt t → (correctAt s ↔ correctAt t))
    : correctAt earlier ↔ correctAt later := transfer _ _ fixed

/-- ST I. 16.8, arg. 4 One cause and three tenses. -/
theorem one_event_would_fix_the_truth_of_its_three_tenses_only_if_reference_alone_determined_truth
    (Person Kind : Type)
    (futureWords pastWords : Kind)
    (sitting : Person)
    (designates : Kind → Person)
    (trueNow : Kind → Prop)
    (reference : designates futureWords = sitting ∧ designates pastWords = sitting)
    (tense : ¬ trueNow futureWords ∧ trueNow pastWords)
    : ¬ (∀ p q, designates p = designates q → (trueNow p ↔ trueNow q)) := (the_same_nativity_can_be_designated_by_tensed_expressions_whose_truth_conditions_differ Person Kind futureWords pastWords sitting designates trueNow reference tense).2

/-- ST I. 16.8, s. c. The plural psalm used for change. -/
theorem the_psalms_report_of_diminished_human_truth_requires_a_difference_over_time
    (Person Kind : Type)
    (earlier later : Person)
    (presentAmong : Person → Kind → Prop)
    (loss : ∃ x, presentAmong earlier x ∧ ¬ presentAmong later x)
    : earlier ≠ later ∧ ¬ (∀ x, presentAmong earlier x ↔ presentAmong later x) := by
  obtain ⟨x,hx,absent⟩ := loss
  exact ⟨fun e => absent (e ▸ hx),fun h => absent ((h _).1 hx)⟩

/-- ST I. 16.8, co. The two ends of conformity. -/
theorem a_true_opinion_can_become_false_when_only_the_judgment_changes_or_only_the_object_changes
    (Person Kind : Type)
    (earlier later : Person)
    (opinion reality : Person → Kind)
    (initial : opinion earlier = reality earlier)
    : (opinion earlier = opinion later → reality earlier ≠ reality later → opinion later ≠ reality later) ∧ (reality earlier = reality later → opinion earlier ≠ opinion later → opinion later ≠ reality later) := by
  constructor
  · exact fun fixed changed => conformity_and_the_two_sources_of_variation Person Kind earlier later opinion reality initial fixed changed
  · intro fixed changed
    exact fun e => conformity_and_the_two_sources_of_variation Person Kind earlier later reality opinion initial.symm fixed changed e.symm

/-- ST I. 16.8, co. A changing creature can be immutably known. -/
theorem a_fixed_divine_assessment_of_every_dated_fact_preserves_truth_across_changes_in_the_creature
    (Kind : Type)
    (seated standing : Kind)
    (sits : Kind → Prop)
    (knownSeatedAt : Kind → Kind → Prop)
    (change : sits seated ∧ ¬ sits standing)
    (complete : ∀ s t, knownSeatedAt s t ↔ sits t)
    : ∀ s, knownSeatedAt s seated ∧ ¬ knownSeatedAt s standing := a_tensed_statement_changes_truth_value_while_the_truth_about_each_date_stays_fixed Kind seated standing sits knownSeatedAt change complete

/-- ST I. 16.8, ad 1 What Augustine’s argument concerns. -/
theorem augustines_unaltered_measure_is_compatible_with_several_degrees_of_human_recognition
    (Person Kind : Type)
    (earlier later : Person)
    (standardSeen : Person → Kind)
    (degree : Person → Nat)
    (stable : standardSeen earlier = standardSeen later)
    (development : degree earlier < degree later)
    : standardSeen earlier = standardSeen later ∧ degree earlier ≠ degree later := ⟨stable,Nat.ne_of_lt development⟩

/-- ST I. 16.8, ad 2 Generation and corruption by accident. -/
theorem a_particular_truth_can_cease_while_another_truth_remains
    (Kind : Type)
    (sittingReport standingReport : Kind)
    (firstTrue laterTrue : Kind → Prop)
    (reports : firstTrue sittingReport ∧ ¬ laterTrue sittingReport ∧ laterTrue standingReport)
    : (∃ x, firstTrue x ∧ ¬ laterTrue x) ∧ (∃ x, laterTrue x) ∧ sittingReport ≠ standingReport := ⟨⟨sittingReport,reports.1,reports.2.1⟩,⟨standingReport,reports.2.2⟩,fun e => reports.2.1 (e ▸ reports.2.2)⟩

/-- ST I. 16.8, ad 3 Two rectitudes of a sentence. -/
theorem the_assigned_meaning_of_socrates_sits_persists_while_its_assertoric_truth_changes
    (Kind : Type)
    (seated risen : Kind)
    (sits retainsMeaning correctUse : Kind → Prop)
    (event : sits seated ∧ ¬ sits risen)
    (sign : ∀ t, retainsMeaning t)
    (criterion : ∀ t, correctUse t ↔ sits t)
    : (retainsMeaning seated ∧ correctUse seated) ∧ retainsMeaning risen ∧ ¬ correctUse risen := ⟨⟨sign _,(criterion _).2 event.1⟩,sign _,fun h => event.2 ((criterion _).1 h)⟩

/-- ST I. 16.8, ad 4 One sitting, differently related times. -/
theorem one_sitting_has_mutually_exclusive_past_present_and_future_positions_at_a_given_date
    (spoken eventTime : Nat)
    : (spoken < eventTime ∨ spoken = eventTime ∨ eventTime < spoken) ∧ ¬ (spoken < eventTime ∧ spoken = eventTime) ∧ ¬ (spoken < eventTime ∧ eventTime < spoken) ∧ ¬ (spoken = eventTime ∧ eventTime < spoken) := by omega

end Aquinas.Prima
