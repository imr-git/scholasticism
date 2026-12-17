import Scholasticism.Aquinas.TheSixWorksAndTheMeaningOfMorningAndEvening

namespace Aquinas.Prima

/-- ST I. 58.7, arg. 1 One day in Genesis. -/
theorem the_singularity_of_the_scriptural_day_entails_singularity_of_act_only_if_each_day_is_assigned_one_injective_cognitive_occasion
    (Person Kind : Type)
    (morning evening : Person)
    (dayOf medium : Person → Kind)
    (oneDay : dayOf morning = dayOf evening)
    (rule : ∀ a b, dayOf a = dayOf b → a = b)
    : morning = evening ∧ medium morning = medium evening := by
  have e := rule _ _ oneDay
  exact ⟨e,congrArg medium e⟩

/-- ST I. 58.7, arg. 2 The angels always see the Father’s face. -/
theorem unbroken_morning_contemplation_would_exclude_every_distinct_concurrent_operation_under_an_unrestricted_one_operation_rule
    (Kind : Type)
    (morning evening : Kind)
    (activeAt : Kind → Nat → Prop)
    (vision : ∀ t, activeAt morning t)
    (exclusive : ∀ t x y, activeAt x t → activeAt y t → x = y)
    (distinct : morning ≠ evening)
    : ∀ t, ¬ activeAt evening t := by
  intro t e
  exact distinct (exclusive _ _ _ (vision t) e)

/-- ST I. 58.7, arg. 3 The passing of what is partial. -/
theorem extending_the_displacement_of_the_partial_to_every_lesser_cognition_would_make_the_lesser_and_the_more_perfect_incompatible
    (Kind : Type)
    (morning evening : Kind)
    (clarity : Kind → Nat)
    (present : Kind → Prop)
    (grade : clarity evening < clarity morning)
    (perfected : present morning)
    (displacement : ∀ x y, clarity x < clarity y → present y → ¬ present x)
    : ¬ present evening ∧ morning ≠ evening := by
  refine ⟨displacement _ _ grade perfected,?_⟩
  intro e
  subst evening
  omega

/-- ST I. 58.7, s. c. The wording of Literal Genesis IV.23.40. -/
theorem augustines_comparative_estimate_excludes_identifying_the_two_acts_under_a_single_unchanging_measure_of_clarity
    (Kind : Type)
    (inWord inNature : Kind)
    (clarity : Kind → Nat)
    (comparison : clarity inNature < clarity inWord)
    : inNature ≠ inWord ∧ ¬ (clarity inWord ≤ clarity inNature) := by
  constructor
  · intro e
    subst inWord
    omega
  · omega

/-- ST I. 58.7, co. What the preposition marks. -/
theorem a_real_nature_can_be_the_object_of_knowledge_through_an_innate_form_without_being_the_source_from_which_that_form_was_abstracted
    (Person Kind : Type)
    (angel : Person)
    (form : Kind)
    (naturalForm abstracted connatural representsActual : Kind → Person → Prop)
    (reliesOnSense : Person → Prop)
    (given : naturalForm form angel)
    (object : representsActual form angel)
    (sources : ∀ f, naturalForm f angel → abstracted f angel ∨ connatural f angel)
    (extraction : ∀ f, abstracted f angel → reliesOnSense angel)
    (independence : ¬ reliesOnSense angel)
    : (connatural form angel ∧ representsActual form angel) ∧ ¬ abstracted form angel := by
  have k := connatural_species_without_sensory_abstraction Person Kind angel naturalForm abstracted connatural reliesOnSense sources extraction independence form given
  exact ⟨⟨k,object⟩,fun h => independence (extraction _ h)⟩

/-- ST I. 58.7, co. One medium and two aspects. -/
theorem a_single_act_of_vision_in_the_word_can_reach_both_the_exemplar_and_the_created_things_own_being
    (Person Kind : Type)
    (exemplar realized : Person)
    (word : Kind)
    (revealed : Person → Prop)
    (through : Person → Kind → Prop)
    (actFor : Kind → Nat)
    (sees : Person → Nat → Prop)
    (aspects : exemplar ≠ realized)
    (displayed : revealed exemplar ∧ revealed realized)
    (medium : ∀ x, revealed x → through x word)
    (exercise : ∀ x f, through x f → sees x (actFor f))
    : (∃ a, sees exemplar a ∧ sees realized a) ∧ exemplar ≠ realized := by
  have k := one_form_can_unite_several_objects_in_an_act Person Kind Nat word revealed through actFor sees medium exercise exemplar realized displayed.1 displayed.2
  exact ⟨k,aspects⟩

/-- ST I. 58.7, co. Two media and one creature. -/
theorem two_cognitions_of_one_creature_through_the_uncreated_word_and_an_innate_form_are_distinct_under_individuation_by_medium
    (Person Kind : Type)
    (morning evening : Person)
    (medium : Person → Kind)
    (word innate : Kind)
    (objectOf : Person → Kind)
    (m : medium morning = word)
    (e : medium evening = innate)
    (distinction : word ≠ innate)
    (oneWork : objectOf morning = objectOf evening)
    : morning ≠ evening ∧ ¬ (∀ x y, objectOf x = objectOf y → x = y) := by
  have d := distinguishing_acts_by_their_cognitive_media Person Kind morning evening medium word innate m e distinction
  exact ⟨d,fun injective => d (injective _ _ oneWork)⟩

/-- ST I. 58.7, ad 1 How the day is numbered. -/
theorem counting_one_work_in_one_day_does_not_impose_one_cognitive_act_for_that_work
    (Person Kind : Type)
    (morning evening : Person)
    (medium objectOf : Person → Kind)
    (word innate : Kind)
    (m : medium morning = word)
    (e : medium evening = innate)
    (distinct : word ≠ innate)
    (object : objectOf morning = objectOf evening)
    : objectOf morning = objectOf evening ∧ ¬ (∀ x y, objectOf x = objectOf y → x = y) := by
  have k := two_cognitions_of_one_creature_through_the_uncreated_word_and_an_innate_form_are_distinct_under_individuation_by_medium Person Kind morning evening medium word innate objectOf m e distinct object
  exact ⟨object,k.2⟩

/-- ST I. 58.7, ad 2 When one operation is referred to another. -/
theorem the_concurrent_intention_of_an_end_and_its_means_gives_a_counterexample_to_the_exclusion_of_all_ordered_concurrent_acts
    (Kind : Type)
    (endAct meansAct evening morning : Kind)
    (related : Kind → Kind → Prop)
    (timeOf : Kind → Nat)
    (means : related meansAct endAct ∧ meansAct ≠ endAct)
    (praise : related evening morning)
    (orderedExercise : ∀ x y, related x y → timeOf x = timeOf y)
    : timeOf evening = timeOf morning ∧ ¬ (∀ x y, timeOf x = timeOf y → x = y) := by
  exact ⟨orderedExercise _ _ praise,fun single => means.2 (single _ _ (orderedExercise _ _ means.1))⟩

/-- ST I. 58.7, ad 3 Opposed and compatible imperfections. -/
theorem vision_displaces_faith_under_the_description_of_what_is_unseen_while_two_grounds_for_the_same_conclusion_can_survive_together
    (Person Kind : Type)
    (object : Person)
    (stronger weaker : Kind)
    (sees believesAsUnseen : Person → Prop)
    (grounds : Kind → Person → Prop)
    (strength : Kind → Nat)
    (vision : sees object)
    (faith : ∀ x, believesAsUnseen x → ¬ sees x)
    (reasons : grounds stronger object ∧ grounds weaker object)
    (unequal : strength weaker < strength stronger)
    : ¬ believesAsUnseen object ∧ ¬ (∀ x y p, strength x < strength y → grounds y p → ¬ grounds x p) := by
  exact ⟨fun b => faith _ b vision,fun excludes => excludes _ _ _ unequal reasons.1 reasons.2⟩

end Aquinas.Prima
