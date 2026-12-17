import Scholasticism.Lombard.CreatedVestigeArguments
import Scholasticism.Aquinas.TheInstantOfArrivalAndTheTimeOfAJourney

namespace Aquinas.Prima

/-- ST I. 54.1, arg. 1 Aristotle’s active intellect and its commentator. -/
theorem the_active_intellects_being_actual_in_its_substance_yields_identity_with_a_token_act_only_on_an_added_interpretation
    (Kind : Type)
    (intellect angel : Kind)
    (actualByNature ownAct : Kind → Prop)
    (simpler : Kind → Kind → Prop)
    (textual : actualByNature intellect)
    (reading : ∀ x, actualByNature x → ownAct x)
    (rank : simpler angel intellect)
    (transfer : ∀ x y, simpler x y → ownAct y → ownAct x)
    : ownAct intellect ∧ ownAct angel := by
  have h := reading _ textual
  exact ⟨h,transfer _ _ rank h⟩

/-- ST I. 54.1, arg. 2 The action of intellect and the being of a living thing. -/
theorem the_chain_from_understanding_to_life_to_essence_requires_the_same_referent_of_life_at_both_steps
    (Kind : Type)
    (act operativeLife subsistingLife essence : Kind)
    (operation : act = operativeLife)
    (subject : subsistingLife = essence)
    : (act = essence ↔ operativeLife = subsistingLife) := by
  constructor
  · intro h
    exact operation.symm.trans (h.trans subject.symm)
  · intro h
    exact operation.trans (h.trans subject)

/-- ST I. 54.1, arg. 3 Self-knowledge and the alleged middle. -/
theorem identical_subject_and_object_determine_a_middle_term_only_if_it_lies_between_them_in_the_requisite_order
    (knower object act : Nat)
    (self : knower = object)
    (intermediate : knower ≤ act ∧ act ≤ object)
    : act = knower ∧ act = object := by omega

/-- ST I. 54.1, s. c. The comparison with the act of being. -/
theorem a_created_substances_distinction_from_its_act_of_being_excludes_identity_with_its_operation_if_operation_is_even_further_removed
    (Kind : Type)
    (essence being operation : Kind)
    (creation : essence ≠ being)
    (proximity : essence = operation → essence = being)
    : essence ≠ operation ∧ ¬ (essence = being ∧ essence = operation) := by
  exact ⟨fun h => creation (proximity h),fun h => creation h.1⟩

/-- ST I. 54.1, co. What is required for identity with one’s own act. -/
theorem the_created_subjects_receptivity_excludes_identity_with_the_actuality_of_its_operative_power_on_the_pure_act_principle
    (Person Kind : Type)
    (angel : Person)
    (essence act : Person → Kind)
    (receptive pure : Person → Prop)
    (creature : receptive angel)
    (purity : ∀ x, pure x → ¬ receptive x)
    (identity : ∀ x, essence x = act x → pure x)
    : ¬ pure angel ∧ essence angel ≠ act angel := by
  have no := fun h => purity _ h creature
  exact ⟨no,fun same => no (identity _ same)⟩

/-- ST I. 54.1, co. Subsisting intellection and the plurality of angels. -/
theorem two_distinct_created_minds_cannot_each_be_unreceived_subsistent_intellection_if_that_account_has_a_unique_bearer
    (Person Kind : Type)
    (first second god : Person)
    (essence act : Person → Kind)
    (subsistent : Person → Prop)
    (creatures : first ≠ god ∧ second ≠ god)
    (separate : first ≠ second)
    (implication : ∀ x, essence x = act x → subsistent x)
    (unique : ∀ x, subsistent x → x = god)
    : (essence first ≠ act first ∧ essence second ≠ act second) ∧ ¬ (subsistent first ∧ subsistent second) := by
  have f := a_created_intellect_is_not_subsistent_intellection Person Kind first god essence act subsistent creatures.1 implication unique
  have s := a_created_intellect_is_not_subsistent_intellection Person Kind second god essence act subsistent creatures.2 implication unique
  exact ⟨⟨f,s⟩,fun h => separate ((unique _ h.1).trans (unique _ h.2).symm)⟩

/-- ST I. 54.1, co. Unequal participation. -/
theorem graded_intellectual_perfection_is_inconsistent_with_every_intellect_possessing_the_same_unparticipated_degree
    (Kind : Type)
    (first second : Kind)
    (grade : Kind → Nat)
    (unreceived : Kind → Prop)
    (full : Nat)
    (degrees : grade first < grade second)
    (account : ∀ x, unreceived x → grade x = full)
    : ¬ (unreceived first ∧ unreceived second) ∧ ¬ (∀ x, unreceived x) := by
  have no := fun h : unreceived first ∧ unreceived second => (Nat.ne_of_lt degrees) ((account _ h.1).trans (account _ h.2).symm)
  exact ⟨no,fun all => no ⟨all _,all _⟩⟩

/-- ST I. 54.1, ad 1 Predication by accompaniment. -/
theorem concomitance_whenever_the_active_power_is_ready_does_not_identify_the_power_with_the_ensuing_exercise
    (Person Kind : Type)
    (active receptive : Person)
    (before later : Kind)
    (existsAt operating : Person → Kind → Prop)
    (agency : ∀ t, existsAt active t → operating active t)
    (prior : existsAt receptive before ∧ ¬ operating receptive before)
    (laterAct : operating receptive later)
    : (before ≠ later ∧ active ≠ receptive) ∧ ¬ (∀ x t, existsAt x t → operating x t) := by
  exact ⟨⟨fun e => prior.2 (e ▸ laterAct),fun e => prior.2 (e ▸ agency before (e ▸ prior.1))⟩,fun general => prior.2 (general _ _ prior.1)⟩

/-- ST I. 54.1, ad 2 Augustine’s one life and Lombard’s reading. -/
theorem the_one_life_of_memory_understanding_and_will_can_be_the_same_bearer_of_distinct_natural_powers
    (Person Kind : Type)
    (memory intellect will : Person)
    (mind : Kind)
    (bearer : Person → Kind)
    (distinction : memory ≠ intellect)
    (unity : bearer memory = mind ∧ bearer intellect = mind ∧ bearer will = mind)
    : (∃ f g, f ≠ g ∧ bearer f = bearer g) ∧ (bearer will = mind ∧ ¬ (∀ f g, bearer f = bearer g → f = g)) := by
  have h := Lombard.distinct_faculties_can_belong_to_one_mind memory intellect mind bearer distinction unity.1 unity.2.1
  exact ⟨h,unity.2.2,fun hAll => distinction (hAll _ _ (unity.1.trans unity.2.1.symm))⟩

/-- ST I. 54.1, ad 2 Running and the act of running. -/
theorem two_names_for_the_same_operative_exercise_need_not_name_the_essence_of_the_person_who_exercises_it
    (Kind : Type)
    (abstractName concreteName exercise essence : Kind)
    (grammar : abstractName = exercise ∧ concreteName = exercise)
    (differs : exercise ≠ essence)
    : (abstractName = concreteName ∧ abstractName ≠ essence) ∧ concreteName ≠ essence := by
  exact ⟨⟨grammar.1.trans grammar.2.symm,fun e => differs (grammar.1.symm.trans e)⟩,fun e => differs (grammar.2.symm.trans e)⟩

/-- ST I. 54.1, ad 3 Transitive action and immanent knowing. -/
theorem the_one_subject_known_by_itself_can_be_the_source_and_object_of_a_further_act_distinct_from_its_essence
    (Person Kind : Type)
    (angel : Person)
    (essence act : Person → Kind)
    (knows united : Person → Person → Prop)
    (selfKnowledge : knows angel angel)
    (condition : ∀ x y, knows x y → united x y)
    (received : act angel ≠ essence angel)
    : (united angel angel ∧ act angel ≠ essence angel) ∧ ¬ (∀ x, knows x x → act x = essence x) := by
  exact ⟨⟨condition _ _ selfKnowledge,received⟩,fun all => received (all _ selfKnowledge)⟩

end Aquinas.Prima
