import Scholasticism.Aquinas.NaturalPracticalPrinciplesAndTheHabitCalledSynderesis

namespace Aquinas.Prima

/-- ST I. 79.13, arg. 1 Origen’s proposed guide of the soul. -/
theorem a_moral_guide_can_accuse_the_soul_it_guides_without_itself_being_the_subject_of_the_fault
    (Person Kind : Type)
    (guide soul : Person)
    (fault : Kind)
    (accuses : Person → Person → Kind → Prop)
    (guilty : Person → Kind → Prop)
    (correction : accuses guide soul fault)
    (subject : guilty soul fault)
    (freedom : ¬ guilty guide fault)
    : (guide ≠ soul ∧ accuses guide soul fault) ∧ ¬ (∀ p q k, accuses p q k → guilty q k → guilty p k) := by
  exact ⟨⟨fun e => freedom (e ▸ subject),correction⟩,fun all => freedom (all _ _ _ correction subject)⟩

/-- ST I. 79.13, arg. 2 The grammar of Titus. -/
theorem calling_conscience_defiled_entails_that_it_is_a_faculty_only_if_the_term_places_the_fault_in_its_subject
    (Kind : Type)
    (conscience : Kind)
    (calledDefiled bearsFault power : Kind → Prop)
    (textual : calledDefiled conscience)
    (literal : ∀ k, calledDefiled k → bearsFault k)
    (subject : ∀ k, bearsFault k → power k)
    : bearsFault conscience ∧ power conscience := by
  have h := literal _ textual
  exact ⟨h,subject _ h⟩

/-- ST I. 79.13, arg. 3 Remaining always and drawing on many habits. -/
theorem eliminating_act_and_habit_from_the_three_options_depends_on_two_independent_exclusions
    (actCase habitCase facultyCase : Prop)
    (division : actCase ∨ habitCase ∨ facultyCase)
    (exclusions : ¬ actCase ∧ ¬ habitCase)
    : facultyCase := by
  exact ((division.resolve_left exclusions.1).resolve_left exclusions.2)

/-- ST I. 79.13, s. c. What can be laid aside. -/
theorem setting_aside_a_specific_erroneous_judgment_is_compatible_with_retaining_the_power_to_judge
    (Person Kind : Type)
    (first later : Person)
    (dictate : Kind)
    (holds : Person → Kind → Prop)
    (hasPower : Person → Prop)
    (before : holds first dictate)
    (correction : ¬ holds later dictate)
    (capacity : hasPower first ∧ hasPower later)
    : (first ≠ later ∧ hasPower later ∧ ¬ holds later dictate) ∧ ¬ (∀ t, hasPower t → holds t dictate) := by
  exact ⟨⟨fun e => correction (e ▸ before),capacity.2,correction⟩,fun all => correction (all _ capacity.2)⟩

/-- ST I. 79.13, co. Knowing in relation to an action. -/
theorem using_knowledge_to_reach_a_determinate_judgment_about_ones_own_action_is_an_exercise_of_knowing
    (Person Kind : Type)
    (conscience : Person)
    (deed : Kind)
    (applies : Person → Kind → Prop)
    (operation faculty : Person → Prop)
    (particular : applies conscience deed)
    (exercise : ∀ j d, applies j d → operation j)
    (distinction : ∀ j, operation j → ¬ faculty j)
    : (operation conscience ∧ ¬ faculty conscience) ∧ (∃ d, applies conscience d) := by
  have h := conscience_applies_knowledge_to_an_individual_deed Person Kind conscience deed applies operation faculty particular exercise distinction
  exact ⟨h,⟨_,particular⟩⟩

/-- ST I. 79.13, co. Retrospective testimony. -/
theorem knowledge_of_one_own_previous_words_can_bear_witness_before_any_new_verdict_on_their_morality
    (Person Kind : Type)
    (speaker : Person)
    (curse : Kind)
    (did remembers testifies : Person → Kind → Prop)
    (action : did speaker curse)
    (recollection : remembers speaker curse)
    (witness : ∀ p d, did p d → remembers p d → testifies p d)
    : testifies speaker curse ∧ (∃ d, did speaker d ∧ remembers speaker d) := by
  exact ⟨witness _ _ action recollection,⟨_,action,recollection⟩⟩

/-- ST I. 79.13, co. Prospective direction. -/
theorem a_prospective_judgment_can_bind_a_person_about_an_act_that_has_yet_to_be_done
    (Person Kind : Type)
    (judge : Person)
    (course : Kind)
    (required done : Kind → Prop)
    (applies binds : Person → Kind → Prop)
    (rule : required course)
    (connection : applies judge course)
    (direction : ∀ p d, required d → applies p d → binds p d)
    (future : ¬ done course)
    : (binds judge course ∧ ¬ done course) ∧ ¬ (∀ p d, binds p d → done d) := by
  have h := direction _ _ rule connection
  exact ⟨⟨h,future⟩,fun all => future (all _ _ h)⟩

/-- ST I. 79.13, co. Excuse and accusation. -/
theorem opposed_retrospective_verdicts_can_apply_one_standard_to_two_completed_actions
    (Kind : Type)
    (right wrong : Kind)
    (done accords excused accused : Kind → Prop)
    (facts : done right ∧ done wrong)
    (distinction : accords right ∧ ¬ accords wrong)
    (goodCase : ∀ d, done d → accords d → excused d)
    (badCase : ∀ d, done d → ¬ accords d → accused d)
    : (excused right ∧ accused wrong ∧ right ≠ wrong) ∧ ¬ (∀ x y, done x → done y → (accords x ↔ accords y)) := by
  exact ⟨⟨goodCase _ facts.1 distinction.1,badCase _ facts.2 distinction.2,fun e => distinction.2 (e ▸ distinction.1)⟩,fun all => distinction.2 ((all _ _ facts.1 facts.2).1 distinction.1)⟩

/-- ST I. 79.13, co. Basil’s tribunal and the name carried over to its principle. -/
theorem basils_natural_criterion_can_be_present_while_the_person_passes_a_crooked_verdict_on_a_particular_choice
    (Person : Type)
    (upright erring : Person)
    (criterion judgesStraight favorsVirtue favorsVice : Person → Prop)
    (common : criterion upright ∧ criterion erring)
    (cases : favorsVirtue upright ∧ favorsVice erring)
    (correct : ∀ p, favorsVirtue p → judgesStraight p)
    (crooked : ∀ p, favorsVice p → ¬ judgesStraight p)
    : (criterion upright ∧ judgesStraight upright ∧ criterion erring ∧ ¬ judgesStraight erring) ∧ ¬ (∀ p, criterion p → judgesStraight p) := by
  have n := crooked _ cases.2
  exact ⟨⟨common.1,correct _ cases.1,common.2,n⟩,fun all => n (all _ common.2)⟩

/-- ST I. 79.13, co. John of Damascus on the law of the mind. -/
theorem the_law_of_the_mind_can_agree_with_a_precept_even_when_the_person_acts_against_it
    (Kind : Type)
    (rule : Kind)
    (approves follows opposedAction : Kind → Prop)
    (conscience : approves rule)
    (struggle : opposedAction rule)
    (opposition : ∀ x, opposedAction x → ¬ follows x)
    : (approves rule ∧ ¬ follows rule) ∧ ¬ (∀ x, approves x → follows x) := by
  have n := opposition _ struggle
  exact ⟨⟨conscience,n⟩,fun all => n (all _ conscience)⟩

/-- ST I. 79.13, ad 1 The spirit of the mind. -/
theorem a_directive_issued_by_the_mind_can_be_named_from_the_mind_that_issues_it_without_becoming_the_mind
    (Person Kind : Type)
    (mind : Person)
    (first second : Kind)
    (author : Kind → Person)
    (namedFrom : Kind → Person → Prop)
    (origin : author first = mind ∧ author second = mind)
    (rulings : first ≠ second)
    (transfer : ∀ d, namedFrom d (author d))
    : (namedFrom first mind ∧ namedFrom second mind) ∧ ¬ (∀ a b, author a = author b → a = b) := by
  exact ⟨⟨origin.1 ▸ transfer first,origin.2 ▸ transfer second⟩,fun all => rulings (all _ _ (origin.1.trans origin.2.symm))⟩

/-- ST I. 79.13, ad 2 Where defilement is located. -/
theorem an_act_of_conscience_can_have_a_known_fault_as_its_content_while_the_person_bears_the_fault
    (Person Kind : Type)
    (thinker : Person)
    (fault : Kind)
    (commits knows : Person → Kind → Prop)
    (faultOfKnowing : Person → Kind → Prop)
    (subject : commits thinker fault)
    (aware : knows thinker fault)
    (sound : ¬ faultOfKnowing thinker fault)
    : (commits thinker fault ∧ knows thinker fault ∧ ¬ faultOfKnowing thinker fault) ∧ ¬ (∀ p d, commits p d → knows p d → faultOfKnowing p d) := by
  exact ⟨⟨subject,aware,sound⟩,fun all => sound (all _ _ subject aware)⟩

/-- ST I. 79.13, ad 3 Remaining in the cause. -/
theorem a_persisting_first_habit_can_support_two_further_habits_and_their_particular_judgments_without_continuous_exercise
    (Person Kind : Type)
    (first second : Person)
    (root : Kind)
    (dependsOn : Person → Kind → Prop)
    (operates : Person → Prop)
    (branches : dependsOn first root ∧ dependsOn second root)
    (different : first ≠ second)
    (quiet : ¬ operates first)
    : (∃ source, dependsOn first source ∧ dependsOn second source ∧ first ≠ second) ∧ ¬ (∀ h k, dependsOn h k → operates h) := by
  exact ⟨⟨_,branches.1,branches.2,different⟩,fun all => quiet (all _ _ branches.1)⟩

end Aquinas.Prima
