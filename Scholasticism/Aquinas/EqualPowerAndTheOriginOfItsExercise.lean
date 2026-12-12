import Scholasticism.Aquinas.ThreeAccountsOfPersonalIndwelling

namespace Aquinas.Prima

/-- ST I. 42.6, arg. 1 What the Son cannot do from himself. -/
theorem measuring_power_by_unreceived_origin_would_make_the_father_greater_in_power
    (Person Kind : Type)
    (father son : Person)
    (fromSelf : Person → Prop)
    (canDo : Person → Kind → Prop)
    (source : fromSelf father)
    (sonship : ¬ fromSelf son)
    (measure : ∀ a b, fromSelf a → ¬ fromSelf b → (∃ w, canDo a w ∧ ¬ canDo b w))
    : (∃ w, canDo father w ∧ ¬ canDo son w) ∧ ¬ (∀ w, canDo father w → canDo son w) := by
  obtain ⟨w,f,s⟩ := measure _ _ source sonship
  exact ⟨⟨w,f,s⟩,fun general => s (general _ f)⟩

/-- ST I. 42.6, arg. 2 Command, showing and hearing. -/
theorem the_command_and_instruction_texts_yield_inferiority_only_if_the_relation_also_ranks_power
    (Person : Type)
    (father son : Person)
    (commands demonstratesTo listens : Person → Person → Prop)
    (rank : Person → Nat)
    (charge : commands father son)
    (lesson : demonstratesTo father son ∧ listens son father)
    (rule : (∀ x y, commands x y → rank y < rank x) ∨ (∀ x y, demonstratesTo x y → listens y x → rank y < rank x))
    : rank son < rank father ∧ rank son ≠ rank father := by
  have lt := rule.elim (fun c => c _ _ charge) (fun t => t _ _ lesson.1 lesson.2)
  exact ⟨lt,Nat.ne_of_lt lt⟩

/-- ST I. 42.6, arg. 3 Augustine’s test and the range of its subject. -/
theorem treating_ability_to_beget_as_an_object_of_power_required_of_every_person_would_exclude_the_sons_equal_power
    (Person : Type)
    (father son : Person)
    (begets : Person → Person → Prop)
    (samePower : Person → Person → Prop)
    (birth : begets father son)
    (terminal : ∀ x, ¬ begets son x)
    (transfer : ∀ p q, samePower p q → (∃ x, begets p x) → (∃ y, begets q y))
    : ¬ samePower father son ∧ (∃ p, begets p son) := by
  refine ⟨?_,⟨father,birth⟩⟩
  intro eq
  obtain ⟨y,h⟩ := transfer _ _ eq ⟨son,birth⟩
  exact terminal _ h

/-- ST I. 42.6, s. c. Scope and manner in John. -/
theorem whatever_work_the_father_performs_is_performed_by_the_son_in_the_same_manner_in_johns_testimony
    (Person Kind : Type)
    (father son : Person)
    (performs : Person → Kind → Prop)
    (manner : Person → Kind → Kind)
    (john : ∀ w, performs father w → performs son w ∧ manner son w = manner father w)
    : ¬ (∃ w, performs father w ∧ ¬ performs son w) ∧ ¬ (∃ w, performs father w ∧ manner son w ≠ manner father w) := ⟨fun ⟨w,h,no⟩ => no (john w h).1,fun ⟨w,h,d⟩ => d (john w h).2⟩

/-- ST I. 42.6, co. From natural perfection to power. -/
theorem equal_filial_perfection_carries_the_same_range_of_agency_and_the_same_reason_applies_to_the_spirit
    (Person Kind : Type)
    (father son spirit : Person)
    (perfection : Person → Nat)
    (sourceDefect develops : Person → Prop)
    (openAt : Nat → Kind → Prop)
    (canDo : Person → Kind → Prop)
    (bound : perfection son ≤ perfection father)
    (hindrance : ∀ p, perfection p < perfection father → sourceDefect p ∨ develops p)
    (perfect : ∀ p, ¬ sourceDefect p)
    (immediate : ∀ p, ¬ develops p)
    (spiritFullness : perfection spirit = perfection father)
    (belongs : ∀ p w, canDo p w ↔ openAt (perfection p) w)
    : perfection son = perfection father ∧ (∀ w, canDo son w ↔ canDo father w) ∧ (∀ w, canDo spirit w ↔ canDo son w) := by
  have h := the_two_created_causes_of_incomplete_filial_perfection_are_absent_in_divine_generation Person (fun p => perfection p < perfection father) sourceDefect develops hindrance perfect immediate
  have equal := Nat.le_antisymm bound (Nat.le_of_not_gt (h.1 son))
  refine ⟨equal,fun w => ?_,fun w => ?_⟩
  · rw [belongs son w,belongs father w,equal]
  · rw [belongs spirit w,belongs son w,spiritFullness,equal]

/-- ST I. 42.6, ad 1 By himself and from himself. -/
theorem the_son_can_act_by_his_own_power_received_from_the_father_in_every_work_the_father_does
    (Person Kind : Type)
    (father son : Person)
    (actsByOwnPower received powerFromSelf : Person → Prop)
    (works : Person → Kind → Prop)
    (exercise : actsByOwnPower son)
    (birth : received son)
    (underived : ∀ p, powerFromSelf p → ¬ received p)
    (scope : ∀ w, works father w → works son w)
    : (∀ w, works father w → works son w) ∧ ¬ powerFromSelf son ∧ ¬ (∀ p, actsByOwnPower p → powerFromSelf p) := by
  have d := Lombard.acting_by_ones_own_natural_power_does_not_require_having_that_power_from_oneself son actsByOwnPower received powerFromSelf exercise birth underived
  exact ⟨scope,fun h => underived _ h birth,d⟩

/-- ST I. 42.6, ad 1 Two tests from the John commentary. -/
theorem the_sea_and_the_creation_of_the_world_exclude_two_readings_of_the_whole_verse_through_the_assumed_humanity
    (Kind : Type)
    (sea creation : Kind)
    (sonHuman fatherPreviouslyBodily fatherWorks : Kind → Prop)
    (walking : sonHuman sea ∧ ¬ fatherPreviouslyBodily sea)
    (creating : fatherWorks creation ∧ ¬ sonHuman creation)
    : ¬ (∀ w, sonHuman w → fatherPreviouslyBodily w) ∧ ¬ (∀ w, fatherWorks w → sonHuman w) := ⟨fun imitates => walking.2 (imitates _ walking.1),fun humanOnly => creating.2 (humanOnly _ creating.1)⟩

/-- ST I. 42.6, ad 2 Showing and hearing. -/
theorem an_eternal_communication_of_knowledge_rules_out_the_stage_of_ignorance_required_by_learning
    (Kind : Type)
    (fatherKnows given : Kind → Prop)
    (sonKnowsAt : Nat → Kind → Prop)
    (communication : ∀ w, fatherKnows w → given w)
    (coeternity : ∀ w, given w → (∀ t, sonKnowsAt t w))
    : (∀ w, fatherKnows w → (∀ t, sonKnowsAt t w)) ∧ ¬ (∃ w t, fatherKnows w ∧ ¬ sonKnowsAt t w) := by
  have h := fun w k => coeternity _ (communication w k)
  exact ⟨h,fun ⟨w,t,k,no⟩ => no (h w k t)⟩

/-- ST I. 42.6, ad 2 The two readings of the command. -/
theorem obedience_to_the_command_in_the_assumed_humanity_does_not_cancel_knowledge_and_will_communicated_in_generation
    (Person Kind : Type)
    (son : Person)
    (work : Kind)
    (obeysHuman knowsEternally willsEternally : Person → Kind → Prop)
    (command : obeysHuman son work)
    (generation : knowsEternally son work ∧ willsEternally son work)
    : (obeysHuman son work ∧ knowsEternally son work) ∧ ¬ (∀ p w, obeysHuman p w → ¬ knowsEternally p w ∨ ¬ willsEternally p w) := ⟨⟨command,generation.1⟩,fun law => (law _ _ command).elim (fun h => h generation.1) (fun h => h generation.2)⟩

/-- ST I. 42.6, ad 3 The same power under opposite relations. -/
theorem one_power_held_in_giving_and_receiving_does_not_distribute_the_relation_of_begetting_to_both_persons
    (Person Kind : Type)
    (father son : Person)
    (power : Person → Kind)
    (begets : Person → Person → Prop)
    (omnipotence : Kind → Prop)
    (birth : begets father son)
    (noActive : ∀ p, ¬ begets son p)
    (shared : power father = power son)
    (fullness : omnipotence (power father))
    : ((∃ x, begets x son) ∧ omnipotence (power son)) ∧ ¬ (∀ p, omnipotence (power p) → (∃ x, begets p x)) := by
  have h := the_active_passive_and_impersonal_readings_of_the_gerund_predicate_different_things_of_the_son Person Kind father son power begets omnipotence birth noActive shared fullness
  exact ⟨⟨h.1.2,h.2⟩,fun fertility => h.1.1 (fertility _ h.2)⟩

end Aquinas.Prima
