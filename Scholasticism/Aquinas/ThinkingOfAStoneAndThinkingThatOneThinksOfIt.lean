import Scholasticism.Aquinas.TheBelieversAwarenessOfFaithAndThePhysiciansReasonForGivingMedicine

namespace Aquinas.Prima

/-- ST I. 87.3, arg. 1 The object and the act. -/
theorem what_is_an_act_in_one_intellection_can_be_the_object_of_a_different_intellection
    (Item : Type)
    (stone first reflection : Item)
    (attends : Item → Item → Prop)
    (firstAct : attends first stone)
    (secondAct : attends reflection first)
    (distinction : first ≠ stone)
    : (attends first stone ∧ first ≠ stone) ∧ (∃ a, attends a first) ∧ ¬ (∀ x y, attends x y → ¬ (∃ z, attends z x)) := by
  exact ⟨⟨firstAct,distinction⟩,⟨reflection,secondAct⟩,fun all => all _ _ firstAct ⟨reflection,secondAct⟩⟩

/-- ST I. 87.3, arg. 2 The regress requires a stronger premise. -/
theorem an_obligation_to_have_the_next_reflection_already_completed_would_preclude_a_last_actual_reflection
    (level : Nat)
    (completed : Nat → Prop)
    (lastCase : completed level ∧ ¬ completed (level+1))
    : ¬ (∀ n, completed n → completed (n+1)) ∧ (∃ n, completed n ∧ ¬ completed (n+1)) := by
  exact ⟨fun law => lastCase.2 (law _ lastCase.1),⟨level,lastCase⟩⟩

/-- ST I. 87.3, arg. 3 Does sight see its own seeing. -/
theorem sight_and_common_sense_can_have_different_roles_with_respect_to_one_visual_act
    (Faculty Object : Type)
    (sight commonSense : Faculty)
    (colour seeing : Object)
    (apprehends : Faculty → Object → Prop)
    (objectCase : apprehends sight colour)
    (reflection : ¬ apprehends sight seeing ∧ apprehends commonSense seeing)
    : (∃ f, apprehends f seeing) ∧ sight ≠ commonSense ∧ colour ≠ seeing := by
  exact ⟨⟨commonSense,reflection.2⟩,fun e => reflection.1 (e.symm ▸ reflection.2),fun e => reflection.1 (e ▸ objectCase)⟩

/-- ST I. 87.3, s. c. The knower who understands that he understands. -/
theorem the_remembered_act_of_understanding_presupposes_reflexive_knowledge_in_augustines_argument_for_mutual_comprehension
    (Object Act : Type)
    (subjectMatter : Object)
    (understands wills : Object → Prop)
    (understandingOf willingOf : Object → Act)
    (knowsAct remembersAct : Act → Prop)
    (exercise : understands subjectMatter)
    (selfAwareness : ∀ x, understands x → knowsAct (understandingOf x))
    (voluntary : ∀ x, wills x → knowsAct (willingOf x))
    (retains : ∀ t, knowsAct t → remembersAct t)
    : (knowsAct (understandingOf subjectMatter) ∧ remembersAct (understandingOf subjectMatter)) ∧ (∀ x, wills x → remembersAct (willingOf x)) := by
  have h := Lombard.self_knowledge_of_understanding_and_willing_gives_memory_of_both_kinds_of_act understands wills understandingOf willingOf knowsAct remembersAct selfAwareness voluntary retains
  exact ⟨⟨selfAwareness _ exercise,h.1 _ exercise⟩,h.2⟩

/-- ST I. 87.3, co. The completed work and the knower. -/
theorem the_house_being_built_and_the_intellect_in_act_exhibit_different_subjects_of_perfection
    (Thing Act : Type)
    (builder house thinker : Thing)
    (building thinking : Act)
    (perfects : Act → Thing → Prop)
    (performer : Act → Thing)
    (work : performer building = builder ∧ perfects building house)
    (distinct : house ≠ builder)
    (immanent : performer thinking = thinker ∧ perfects thinking thinker)
    : (∃ a x, perfects a x ∧ x ≠ performer a) ∧ perfects thinking (performer thinking) ∧ ¬ (∀ a x, perfects a x → x ≠ performer a) := by
  have inner : perfects thinking (performer thinking) := immanent.1.symm ▸ immanent.2
  exact ⟨⟨building,house,work.2,fun e => distinct (e.trans work.1)⟩,inner,fun all => all _ _ inner rfl⟩

/-- ST I. 87.3, co. Two forms of reflexive cognition. -/
theorem divine_identity_and_angelic_joint_understanding_do_not_entail_the_same_identity_of_essence_and_operation
    (Item : Type)
    (divineEssence divineAct angelEssence angelAct : Item)
    (jointlyKnown : Item → Item → Prop)
    (identityCase : divineEssence = divineAct)
    (angelicCase : jointlyKnown angelEssence angelAct ∧ angelEssence ≠ angelAct)
    : divineEssence = divineAct ∧ (∃ x y, jointlyKnown x y ∧ x ≠ y) ∧ ¬ (∀ x y, jointlyKnown x y → x = y) := by
  exact ⟨identityCase,⟨angelEssence,angelAct,angelicCase⟩,fun law => angelicCase.2 (law _ _ angelicCase.1)⟩

/-- ST I. 87.3, co. Object, operation and power. -/
theorem the_stone_precedes_reflection_on_knowing_it_and_through_that_reflection_precedes_knowledge_of_the_faculty
    (Item : Type)
    (stone act intellect : Item)
    (prior : Item → Item → Prop)
    (objectFirst : prior stone act)
    (powerLast : prior act intellect)
    (transitive : ∀ x y z, prior x y → prior y z → prior x z)
    (strict : ∀ x y, prior x y → ¬ prior y x)
    : prior stone intellect ∧ ¬ prior intellect stone ∧ stone ≠ intellect := by
  have h := the_external_object_is_prior_to_the_faculty_in_reflection Item stone act intellect prior objectFirst powerLast transitive
  exact ⟨h,strict _ _ h,fun e => strict _ _ h (e ▸ h)⟩

/-- ST I. 87.3, ad 1 A common object and a connatural starting point. -/
theorem an_intellectual_act_can_be_in_the_scope_of_being_and_truth_without_being_the_first_object_of_human_thought
    (Item : Type)
    (stone act : Item)
    (intelligible first : Item → Prop)
    (material : intelligible stone ∧ first stone)
    (reflective : intelligible act ∧ ¬ first act)
    : (intelligible stone ∧ intelligible act) ∧ stone ≠ act ∧ ¬ (∀ x, intelligible x → first x) := by
  exact ⟨⟨material.1,reflective.1⟩,fun e => reflective.2 (e ▸ material.2),fun all => reflective.2 (all _ reflective.1)⟩

/-- ST I. 87.3, ad 2 Potential iteration after knowing the stone. -/
theorem a_further_reflection_is_always_available_without_requiring_infinitely_many_acts_in_any_one_completed_sequence
    (exhausts : Nat → Prop)
    (finality : ∀ n, exhausts n → (∀ m, ¬ n < m))
    : (∀ n : Nat, n < n+1) ∧ ¬ (∃ n, exhausts n) := by
  have h := each_finite_step_in_a_distinct_enumeration_leaves_a_further_step_while_the_extension_rule_holds_at_every_step exhausts finality
  exact ⟨fun n => by omega,h.2⟩

/-- ST I. 87.3, ad 3 Where the analogy of sense fails. -/
theorem a_condition_imposed_by_material_reception_cannot_alone_exclude_an_immaterial_act_of_reflection
    (Power : Type)
    (sight intellect : Power)
    (usesOrgan knowsOwnAct : Power → Prop)
    (sensory : usesOrgan sight)
    (restriction : ∀ p, usesOrgan p → ¬ knowsOwnAct p)
    (intellectual : knowsOwnAct intellect)
    : (¬ knowsOwnAct sight ∧ ¬ usesOrgan intellect) ∧ ¬ (∀ p, ¬ knowsOwnAct p) := by
  exact ⟨⟨restriction _ sensory,fun organ => restriction _ organ intellectual⟩,fun none => none _ intellectual⟩

end Aquinas.Prima
