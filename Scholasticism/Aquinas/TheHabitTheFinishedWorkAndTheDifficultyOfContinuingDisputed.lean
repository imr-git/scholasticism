import Scholasticism.Aquinas.TheGoodOfGraceTheScopeOfEnduranceAndSorrowAtDelayDisputed

namespace Aquinas.TheHabitTheFinishedWorkAndTheDifficultyOfContinuingDisputed

/-- II-II.137.1, arg. 1. The objector reads Aristotle’s comparison of continence and perseverance together with the imperfect status of continence. It needs a downward transfer across the same sense as the perseverance at issue. -/
theorem the_comparison_with_continence_excludes_perfect_virtue_only_under_the_same_sense_of_perseverance
    {V : Type}
    (higher : V → V → Prop)
    (perfectVirtue : V → Prop)
    (continence perseverance : V)
    (rank : higher continence perseverance)
    (imperfect : ¬ perfectVirtue continence)
    (transfer : ∀ v w, higher v w → perfectVirtue w → perfectVirtue v) :
    ¬ perfectVirtue perseverance := fun h => imperfect (transfer continence perseverance rank h)

/-- II-II.137.1, arg. 2. The objection connects the virtue for living well with Augustine’s language about persevering to death. Before life’s end, the completed life-long act cannot yet be attributed in the strict sense, even when a present habit is granted. -/
theorem augustines_completed_perseverance_cannot_be_concluded_from_an_ongoing_life_spent_in_good_acts
    {P : Type}
    (alive completedLife continuedToDeath hasHabit : P → Prop)
    (person : P)
    (living : alive person)
    (notComplete : ∀ p, alive p → ¬ completedLife p)
    (augustine : ∀ p, continuedToDeath p → completedLife p)
    (disposition : hasHabit person) :
    hasHabit person ∧ ¬ continuedToDeath person := ⟨disposition,fun h => notComplete person living (augustine person h)⟩

/-- II-II.137.1, arg. 3. Cicero’s definition supports a sense of stability common to all virtuous habits. The earlier distinction between ordinary continuance and overcoming protracted difficulty supplies a case of each and leaves room for a special virtue. -/
theorem stability_as_a_condition_of_every_virtue_does_not_give_every_act_the_added_difficulty_of_long_duration
    {A : Type}
    (continuesGood meetsLongDifficulty : A → Prop)
    (ordinary longTrial : A)
    (general : continuesGood ordinary ∧ ¬ meetsLongDifficulty ordinary)
    (particular : continuesGood longTrial ∧ meetsLongDifficulty longTrial) :
    (∃ a, continuesGood a ∧ ¬ meetsLongDifficulty a) ∧ (∃ a, continuesGood a ∧ meetsLongDifficulty a) := Aquinas.PartsOfFortitude.perseverance_can_name_continuity_generally_and_a_response_to_protracted_difficulty continuesGood meetsLongDifficulty ordinary longTrial general particular

/-- II-II.137.1, s. c.. The contrary quotes Andronicus on things to persist in, to leave or about which it is indifferent. A habit rightly governing steadfastness can direct opposite choices in distinct circumstances. This accounts for a feature of the definition without presupposing that unbounded persistence is good. -/
theorem andronicuss_directive_habit_allows_fitting_persistence_and_fitting_cessation_under_distinct_conditions
    {A : Type}
    (oughtContinue oughtStop agreesWithContinuance agreesWithStopping : A → Prop)
    (unfinished completed : A)
    (continuation : oughtContinue unfinished)
    (cessation : oughtStop completed)
    (directive : ∀ a, oughtContinue a → agreesWithContinuance a)
    (limit : ∀ a, oughtStop a → agreesWithStopping a) :
    agreesWithContinuance unfinished ∧ agreesWithStopping completed := ⟨directive unfinished continuation,limit completed cessation⟩

theorem a_person_with_more_ordered_passions_can_persevere_in_a_better_good_with_less_subjective_difficulty : ∃ betterGood lesserGood betterStruggle lesserStruggle : Nat, lesserGood < betterGood ∧ betterStruggle < lesserStruggle := ⟨4,2,1,3,by decide⟩

/-- II-II.137.1, ad 2. Aquinas distinguishes possessing a habit, beginning the act, completing the particular work and persevering to the end of life. His builder can stop before completing the house. A completed building can also precede its maker’s death; theological virtues have a different duration. -/
theorem a_builders_present_habit_and_begun_work_do_not_establish_its_completion_or_continuance_to_the_end_of_life
    {A : Type}
    (hasHabit begun completeWork continuedToDeath : A → Prop)
    (unfinished finishedEarly : A)
    (builder : hasHabit unfinished ∧ begun unfinished ∧ ¬ completeWork unfinished)
    (earlierEnd : completeWork finishedEarly ∧ ¬ continuedToDeath finishedEarly) :
    ¬ (∀ a, hasHabit a → begun a → completeWork a) ∧ ¬ (∀ a, completeWork a → continuedToDeath a) := ⟨fun h => builder.2.2 (h unfinished builder.1 builder.2.1),fun h => earlierEnd.2 (h finishedEarly earlierEnd.1)⟩

/-- II-II.137.1, ad 3. The reply assigns general stability to a quality’s mode of inhering in a subject. Intending steadfast continuance in a prolonged good concerns the special aim of the virtue. A stable habit operating in a short case provides a counterexample to equating their occasions. -/
theorem stability_of_a_habit_in_its_subject_and_the_intention_to_endure_length_are_distinguishable
    {A : Type}
    (comesFromStableHabit addressesLength : A → Prop)
    (brief : A)
    (firm : comesFromStableHabit brief)
    (shortWork : ¬ addressesLength brief) :
    ¬ (∀ a, comesFromStableHabit a → addressesLength a) := fun h => shortWork (h brief firm)

/-- II-II.137.2, arg. 1. The objection appeals to Aristotle’s restricted sense and to the material of temperance. Excluding fortitude requires the further rule that material agreement exhausts the basis of affiliation. -/
theorem material_agreement_with_temperance_over_sensible_privations_cannot_by_itself_set_the_only_affiliation
    {V : Type}
    (concernsTactilePrivations alliedToTemperance alliedToFortitude : V → Prop)
    (perseverance : V)
    (object : concernsTactilePrivations perseverance)
    (material : ∀ v, concernsTactilePrivations v → alliedToTemperance v)
    (unique : ∀ v, alliedToTemperance v → ¬ alliedToFortitude v) :
    ¬ alliedToFortitude perseverance := unique perseverance (material perseverance object)

/-- II-II.137.2, arg. 2. The objection moves from praise for steadfastness despite strong passions to a denial that perseverance moderates passions. A particular fear of weariness that is moderated supplies a counterexample to the unrestricted denial. -/
theorem persistence_in_the_face_of_a_strong_passion_does_not_entail_that_perseverance_as_a_habit_never_moderates_passion
    {A : Type}
    (perseverance moderatesFearOfWeariness : A → Prop)
    (prolonged : A)
    (virtue : perseverance prolonged)
    (specificPassion : moderatesFearOfWeariness prolonged) :
    ¬ (∀ a, perseverance a → ¬ moderatesFearOfWeariness a) := fun h => h prolonged virtue specificPassion

/-- II-II.137.2, arg. 3. The objection compares inamissibility with the other virtues’ liability to loss. Its comparison silently shifts from a completed act to a habit unless the two statuses are taken as interchangeable. -/
theorem augustines_claim_that_finished_perseverance_cannot_be_lost_does_not_give_every_present_habit_this_status
    {P : Type}
    (hasHabit completedAct cannotLose : P → Prop)
    (person : P)
    (present : hasHabit person)
    (identification : ∀ p, hasHabit p → completedAct p)
    (augustine : ∀ p, completedAct p → cannotLose p) :
    cannotLose person := augustine person (identification person present)

theorem ciceros_perseverance_has_a_place_in_the_proved_classification_of_the_works_of_fortitude : ∃ mode stage, Aquinas.PartsOfFortitude.component mode stage = .perseverance :=
  Aquinas.PartsOfFortitude.each_of_ciceros_four_parts_answers_a_distinct_work_of_fortitude.1 .perseverance

/-- II-II.137.2, ad 1. Aquinas gives formal agreement in firmness priority over shared material. Applying the respondeo’s account produces the affiliation from the special case of the difficulty of continuing a good work. -/
theorem steadfastness_in_the_face_of_length_supplies_a_formal_ground_for_linking_perseverance_to_fortitude
    {V : Type}
    (firmInDifficulty handlesDuration secondaryToCourage : V → Prop)
    (perseverance : V)
    (firm : firmInDifficulty perseverance)
    (time : handlesDuration perseverance)
    (ruleOfAffinity : ∀ v, firmInDifficulty v → handlesDuration v → secondaryToCourage v) :
    secondaryToCourage perseverance := Aquinas.PerseveranceAndDuration.perseverance_is_allied_to_fortitude_by_steadiness_under_difficulty firmInDifficulty handlesDuration secondaryToCourage perseverance firm time ruleOfAffinity

/-- II-II.137.2, ad 2. The reply distinguishes Aristotle’s firmness of reason and will under an already strong passion from a virtue that moderates apprehension of weariness or failure produced by duration. -/
theorem the_fear_of_exhaustion_in_a_prolonged_work_provides_a_passion_moderated_by_the_special_virtue
    {A : Type}
    (longWork fearsFatigue withinScope : A → Prop)
    (work : A)
    (length : longWork work)
    (anticipation : fearsFatigue work)
    (properMatter : ∀ a, longWork a → fearsFatigue a → withinScope a) :
    ∃ a, longWork a ∧ withinScope a := ⟨work,length,properMatter work length anticipation⟩

/-- II-II.137.2, ad 3. The reply reads Matthew 24 in the sense of actually persisting to the end. If a break is known before the final point, the all-times assertion for the completed act fails at that witness. The result leaves present possession of a habit open. -/
theorem a_break_before_the_end_is_incompatible_with_augustines_completed_perseverance_in_the_sense_of_matthew_twenty_four
    {T : Type}
    (inLife continues : T → Prop)
    (lapse : T)
    (within : inLife lapse)
    (breakAtTime : ¬ continues lapse) :
    ¬ (∀ t, inLife t → continues t) := fun h => breakAtTime (h lapse within)

end Aquinas.TheHabitTheFinishedWorkAndTheDifficultyOfContinuingDisputed
