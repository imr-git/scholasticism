import Scholasticism.Aquinas.VisionOfGoodnessChoiceAmongMeansAndTheFreedomOfTheBlessed
import Scholasticism.Aquinas.PassionsInChrist

namespace Aquinas.Prima

/-- ST I. 62.9, arg. 1 May perfected charity earn a higher reward?. -/
theorem the_presence_of_perfect_charity_would_increase_the_essential_reward_only_if_its_exercise_still_counted_as_new_merit
    (Person : Type)
    (angel : Person)
    (fullCharity newMerit higherReward : Person → Prop)
    (perfection : fullCharity angel)
    (extension : ∀ x, fullCharity x → newMerit x)
    (proportion : ∀ x, newMerit x → higherReward x)
    : newMerit angel ∧ higherReward angel := by
  have d := extension _ perfection
  exact ⟨d,proportion _ d⟩

/-- ST I. 62.9, arg. 2 Divine use and its beneficiary. -/
theorem useful_angelic_service_further_increases_essential_beatitude_only_if_every_benefit_to_the_minister_is_a_new_essential_reward
    (Person : Type)
    (angel heir : Person)
    (serves : Person → Person → Prop)
    (benefits increases : Person → Prop)
    (ministry : serves angel heir)
    (extension : ∀ x y, serves x y → benefits x)
    (identification : ∀ x, benefits x → increases x)
    : benefits angel ∧ increases angel := by
  have b := extension _ _ ministry
  exact ⟨b,identification _ b⟩

/-- ST I. 62.9, arg. 3 Which maximum measures completion?. -/
theorem a_grade_below_another_grade_yields_further_progress_only_if_every_difference_from_the_absolute_maximum_is_a_defect
    (Person : Type)
    (angel : Person)
    (lessThanMaximum canAdvance defective : Person → Prop)
    (lower : lessThanMaximum angel)
    (blessed : ¬ defective angel)
    (proposed : ∀ x, lessThanMaximum x → ¬ canAdvance x → defective x)
    : canAdvance angel := by
  by_contra h
  exact blessed (proposed _ lower h)

/-- ST I. 62.9, s. c. The traveller and the possessor. -/
theorem merit_as_a_way_to_an_unpossessed_end_excludes_further_progress_in_that_end_for_one_wholly_at_the_terminus
    (Person Kind : Type)
    (angel : Person)
    (glory : Kind)
    (merits progresses onWay whollyAtEnd : Person → Kind → Prop)
    (arrival : whollyAtEnd angel glory)
    (division : ∀ x g, whollyAtEnd x g → ¬ onWay x g)
    (meritRule : ∀ x g, merits x g → onWay x g)
    (progressRule : ∀ x g, progresses x g → onWay x g)
    : ¬ merits angel glory ∧ ¬ progresses angel glory := by
  have n := division _ _ arrival
  exact ⟨fun m => n (meritRule _ _ m),fun p => n (progressRule _ _ p)⟩

/-- ST I. 62.9, co. The object and its mode. -/
theorem one_supreme_truth_can_be_seen_by_two_angels_in_distinct_modes_so_that_the_determinate_term_concerns_the_grade_of_seeing
    (Person Kind : Type)
    (first second : Person)
    (god : Kind)
    (objectOf : Person → Kind)
    (clarity : Person → Nat)
    (common : ∀ p, objectOf p = god)
    (degrees : clarity first < clarity second)
    : (objectOf first = objectOf second ∧ clarity first ≠ clarity second) ∧ ¬ (∀ p q, objectOf p = objectOf q → clarity p = clarity q) := by
  have h := lombards_one_denarius_distinguishes_the_common_object_from_its_clarity_for_johns_two_seers Person Kind first second god objectOf clarity common degrees
  exact ⟨⟨h.1,Nat.ne_of_lt degrees⟩,h.2⟩

/-- ST I. 62.9, co. Finite grades and an unbounded comparison. -/
theorem an_unbounded_family_of_finite_grades_can_have_a_determinate_attained_grade_for_a_particular_seer
    (Person : Type)
    (angel : Person)
    (reached assigned : Person → Nat)
    (arrived : reached angel = assigned angel)
    : (∀ n, (∃ m, reached angel + n < m ∧ m = reached angel + n + 1)) ∧ reached angel = assigned angel ∧ ¬ assigned angel < reached angel := by
  refine ⟨fun n => ⟨reached angel+n+1,Nat.lt_succ_self _,rfl⟩,arrived,?_⟩
  omega

/-- ST I. 62.9, co. Where predestination fixes the terminus. -/
theorem reaching_the_assigned_grade_excludes_a_higher_terminal_grade_for_that_subject_without_excluding_higher_grades_for_others
    (Person : Type)
    (angel other : Person)
    (reached assigned : Person → Nat)
    (advances : Person → Prop)
    (arrived : reached angel = assigned angel)
    (intended : advances angel → (∃ g, reached angel < g ∧ g = assigned angel))
    (higherOther : assigned angel < assigned other)
    : ¬ advances angel ∧ (assigned angel < assigned other ∧ angel ≠ other) := by
  have strict : ∀ g, assigned angel < g → ¬ g = assigned angel := fun g h => Nat.ne_of_gt h
  have fixed := attained_grade_is_the_determinate_end Person Nat angel assigned reached (fun x y => y < x) advances arrived strict intended
  exact ⟨fixed,higherOther,fun e => Nat.ne_of_lt higherOther (congrArg assigned e)⟩

/-- ST I. 62.9, ad 1 Act before and act from an acquired habit. -/
theorem the_same_practice_can_acquire_a_habit_on_the_way_and_express_it_with_delight_after_attainment_without_acquiring_it_again
    (Kind : Type)
    (learning accomplished : Kind)
    (active hasHabit acquires enjoys : Kind → Prop)
    (before : active learning ∧ acquires learning)
    (after : active accomplished ∧ hasHabit accomplished ∧ enjoys accomplished)
    (term : ∀ t, hasHabit t → ¬ acquires t)
    : (acquires learning ∧ enjoys accomplished) ∧ ¬ (∀ t, active t → acquires t) := by
  exact ⟨⟨before.2,after.2.2⟩,fun f => term _ after.2.1 (f _ after.1)⟩

/-- ST I. 62.9, ad 2 The use of a wall to a house. -/
theorem service_can_be_useful_as_a_component_of_an_already_possessed_perfection_without_being_a_means_to_a_further_grade
    (Kind : Type)
    (wall service : Kind)
    (partOfWhole useful earnsMore : Kind → Prop)
    (parts : partOfWhole wall ∧ partOfWhole service)
    (contribution : ∀ a, partOfWhole a → useful a)
    (resting : ¬ earnsMore service)
    : (useful wall ∧ useful service) ∧ ¬ (∀ a, useful a → earnsMore a) := by
  have u := contribution _ parts.2
  exact ⟨⟨contribution _ parts.1,u⟩,fun f => resting (f _ u)⟩

/-- ST I. 62.9, ad 3 Essential and incidental joy. -/
theorem joy_over_a_repentant_person_can_increase_while_the_angels_assigned_clarity_of_vision_stays_fixed
    (Kind : Type)
    (before after : Kind)
    (clarity joy : Kind → Nat)
    (essence : clarity before = clarity after)
    (repentance : joy before < joy after)
    : before ≠ after ∧ ¬ (∀ s t, joy s < joy t → clarity s < clarity t) := by
  exact ⟨fun e => Nat.ne_of_lt repentance (congrArg joy e),fun f => Nat.ne_of_lt (f _ _ repentance) essence⟩

/-- ST I. 62.9, ad 3 Three accounts of what ministry earns. -/
theorem the_summa_can_retain_an_increase_of_incidental_joy_while_declining_to_call_it_merit_in_an_angel_already_at_its_end
    (Person Kind : Type)
    (ministry : Person)
    (essential addedJoy : Kind)
    (possessedBefore master early acquired matureMerit : Person → Kind → Prop)
    (gift : possessedBefore ministry essential)
    (first : master ministry essential)
    (limit : ∀ x g, possessedBefore x g → g = essential → ¬ early x g)
    (earlyJoy : early ministry addedJoy)
    (later : acquired ministry addedJoy ∧ ¬ matureMerit ministry addedJoy)
    : (master ministry essential ∧ ¬ early ministry essential) ∧ (addedJoy ≠ essential ∧ early ministry addedJoy) ∧ (acquired ministry addedJoy ∧ ¬ matureMerit ministry addedJoy) := by
  have h := Lombard.the_soldiers_later_service_and_the_angels_later_joy_give_different_objects_to_the_two_accounts_of_reward ministry essential addedJoy possessedBefore master early gift first limit earlyJoy
  exact ⟨h.1.2,⟨h.2.1,earlyJoy⟩,later⟩

/-- ST I. 62.9, ad 3 Why Christ is a distinct case. -/
theorem christs_possession_of_fruition_and_expectation_of_bodily_glory_provide_the_two_distinct_respects_required_for_the_exception
    (Kind : Type)
    (vision bodilyGlory : Kind)
    (enjoys possesses tends : Kind → Prop)
    (visionHere : enjoys vision)
    (present : ∀ g, enjoys g → possesses g)
    (path : tends bodilyGlory)
    (outstanding : ∀ g, tends g → ¬ possesses g)
    : (possesses vision ∧ ¬ possesses bodilyGlory) ∧ (tends bodilyGlory ∧ vision ≠ bodilyGlory) := by
  have h := Aquinas.PassionsInChrist.attained_vision_and_bodily_glory_still_to_come vision bodilyGlory enjoys possesses tends visionHere present path outstanding
  exact ⟨⟨h.1,outstanding _ h.2.1⟩,h.2⟩

end Aquinas.Prima
