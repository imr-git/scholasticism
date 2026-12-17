import Scholasticism.Aquinas.RankingTheIntellectAndWillInThemselvesAndInRelationToTheirObjects

namespace Aquinas.Prima

/-- ST I. 82.4, arg. 1 Agent and patient in the first objection. -/
theorem a_ranking_by_the_universal_formal_object_of_a_power_does_not_prevent_another_power_from_directing_its_exercise
    (Kind : Type)
    (intellect will : Kind)
    (rank : Kind → Nat)
    (directs : Kind → Kind → Prop)
    (formal : rank will < rank intellect)
    (exercise : directs will intellect)
    : intellect ≠ will ∧ ¬ (∀ x y, directs x y → rank y < rank x) := by
  exact ⟨fun e => Nat.lt_irrefl _ (e ▸ formal),fun all => Nat.lt_asymm formal (all _ _ exercise)⟩

/-- ST I. 82.4, arg. 2 An objection against reciprocal motion. -/
theorem a_thing_moved_as_to_its_end_can_still_move_the_exercise_of_the_power_which_presented_it
    (Kind : Type)
    (intellect will : Kind)
    (specifies activates : Kind → Kind → Prop)
    (orientation : specifies intellect will)
    (exercise : activates will intellect)
    (direction : ∀ x y, specifies x y → ¬ specifies y x)
    : (specifies intellect will ∧ activates will intellect ∧ ¬ specifies will intellect) ∧ ¬ (∀ x y, activates x y → specifies x y) := by
  have n := direction _ _ orientation
  exact ⟨⟨orientation,exercise,n⟩,fun all => n (all _ _ exercise)⟩

/-- ST I. 82.4, arg. 3 Where the regress would arise. -/
theorem a_demand_for_an_earlier_volition_before_every_apprehension_would_exclude_a_first_apprehension_in_a_finite_explanation
    (Person : Type)
    (initial : Person)
    (stage : Person → Nat)
    (understands wills : Person → Prop)
    (first : understands initial ∧ stage initial = 0)
    (prior : ∀ x, wills x → (∃ y, understands y ∧ stage y < stage x))
    : ¬ (∀ x, understands x → (∃ y, wills y ∧ stage y < stage x)) ∧ ¬ wills initial := by
  have n : ∀ y, ¬ stage y < stage initial := by simpa [first.2] using (fun y : Person => Nat.not_lt_zero (stage y))
  exact ⟨fun all => (all _ first.1).elim (fun y h => n y h.2),fun h => (prior _ h).elim (fun y v => n y v.2)⟩

/-- ST I. 82.4, s. c. John of Damascus on acquiring an art. -/
theorem learning_an_art_can_be_a_voluntarily_initiated_intellectual_undertaking
    (Kind : Type)
    (engaged declined : Kind)
    (decides studies : Kind → Prop)
    (choice : decides engaged ∧ ¬ decides declined)
    (scope : ∀ k, studies k ↔ decides k)
    : (studies engaged ∧ ¬ studies declined) ∧ engaged ≠ declined := by
  exact ⟨⟨(scope _).2 choice.1,fun h => choice.2 ((scope _).1 h)⟩,fun e => choice.2 (e ▸ choice.1)⟩

/-- ST I. 82.4, co. The end presented and the agent directing. -/
theorem will_and_intellect_can_each_move_the_other_without_a_cycle_in_either_mode_of_causation
    (Kind : Type)
    (intellect will : Kind)
    (presents directs final active : Kind → Kind → Prop)
    (presentation : presents intellect will)
    (attention : directs will intellect)
    (purpose : ∀ x y, presents x y → final x y)
    (command : ∀ x y, directs x y → active x y)
    (finalOrder : ∀ x y, final x y → ¬ final y x)
    (executiveOrder : ∀ x y, active x y → ¬ active y x)
    : (final intellect will ∧ active will intellect) ∧ ¬ final will intellect ∧ ¬ active intellect will := by
  have h := intellect_and_will_move_each_other_under_different_causes Kind intellect will presents directs final active presentation attention purpose command
  exact ⟨h,finalOrder _ _ h.1,executiveOrder _ _ h.2⟩

/-- ST I. 82.4, co. The king and the cities. -/
theorem one_common_end_can_explain_the_direction_of_multiple_offices_without_abolishing_their_own_ends
    (Person Kind : Type)
    (king first second : Person)
    (cityOf : Person → Kind)
    (realm : Kind)
    (serves : Kind → Kind → Prop)
    (oversees : Person → Person → Prop)
    (towns : cityOf first ≠ cityOf second)
    (localWork : serves (cityOf first) realm ∧ serves (cityOf second) realm)
    (administration : ∀ g, serves (cityOf g) realm → oversees king g)
    : (oversees king first ∧ oversees king second ∧ first ≠ second) ∧ cityOf first ≠ cityOf second := by
  exact ⟨⟨administration _ localWork.1,administration _ localWork.2,fun e => towns (congrArg cityOf e)⟩,towns⟩

/-- ST I. 82.4, co. The scope of the Similitudes. -/
theorem the_power_of_a_resolve_to_direct_thought_and_outward_action_does_not_extend_to_every_vegetative_operation
    (Kind : Type)
    (thinking eating digesting : Kind)
    (canDirect occurs : Kind → Prop)
    (intentional : canDirect thinking ∧ canDirect eating)
    (vegetative : occurs digesting ∧ ¬ canDirect digesting)
    : (canDirect thinking ∧ canDirect eating ∧ ¬ canDirect digesting) ∧ ¬ (∀ a, occurs a → canDirect a) := by
  exact ⟨⟨intentional.1,intentional.2,vegetative.2⟩,fun all => vegetative.2 (all _ vegetative.1)⟩

/-- ST I. 82.4, ad 1 Mutual inclusion under true and good. -/
theorem being_known_and_being_sought_can_each_include_the_other_powers_activity_under_a_different_description
    (Person Kind : Type)
    (agent : Person)
    (cognition volition : Kind)
    (understands wills : Person → Kind → Prop)
    (direction : Kind → Kind → Prop)
    (reflection : understands agent volition ∧ wills agent cognition)
    (orderRule : direction cognition volition)
    (irreflexive : ∀ k, ¬ direction k k)
    : (understands agent volition ∧ wills agent cognition ∧ cognition ≠ volition) ∧ (∃ a, understands a volition ∧ wills a cognition) := by
  exact ⟨⟨reflection.1,reflection.2,fun eq => irreflexive _ (eq ▸ orderRule)⟩,⟨_,reflection⟩⟩

/-- ST I. 82.4, ad 2 The reply about reciprocity. -/
theorem reciprocal_precedence_under_two_descriptions_does_not_invert_the_direction_of_final_causation
    (Kind : Type)
    (intellect will : Kind)
    (specifies activates : Kind → Kind → Prop)
    (endFirst : specifies intellect will)
    (exerciseFirst : activates will intellect)
    (asymmetric : ∀ x y, specifies x y → ¬ specifies y x)
    : activates will intellect ∧ ¬ specifies will intellect := by
  have paired := a_thing_moved_as_to_its_end_can_still_move_the_exercise_of_the_power_which_presented_it Kind intellect will specifies activates endFirst exerciseFirst asymmetric
  exact ⟨paired.1.2.1,paired.1.2.2⟩

/-- ST I. 82.4, ad 3 A finite sequence of apprehension, willing and inquiry. -/
theorem a_first_apprehension_can_supply_a_will_to_investigate_followed_by_another_act_of_understanding
    (Kind : Type)
    (initial resolve inquiry : Kind)
    (stage : Kind → Nat)
    (understands wills : Kind → Prop)
    (history : understands initial ∧ wills resolve ∧ understands inquiry)
    (ordering : stage initial < stage resolve ∧ stage resolve < stage inquiry)
    (start : stage initial = 0)
    : (stage initial < stage inquiry ∧ initial ≠ inquiry) ∧ ¬ (∃ x, wills x ∧ stage x < stage initial) := by
  have h := Nat.lt_trans ordering.1 ordering.2
  exact ⟨⟨h,fun eq => Nat.lt_irrefl _ (eq ▸ h)⟩,fun ⟨x,_,v⟩ => Nat.not_lt_zero _ (start ▸ v)⟩

/-- ST I. 82.4, ad 3 Aristotle on the start of deliberation. -/
theorem denying_a_prior_deliberation_for_every_deliberation_leaves_a_further_question_about_its_first_cause
    (Person Kind : Type)
    (firstInquiry : Person)
    (god : Kind)
    (firstApprehension earlierHumanCounsel : Person → Prop)
    (higherIntellectual : Kind → Prop)
    (firstCauseOf : Kind → Person → Prop)
    (beginning : firstApprehension firstInquiry)
    (orderRule : ∀ q, firstApprehension q → ¬ earlierHumanCounsel q)
    (cause : ∀ q, firstApprehension q → (∃ c, higherIntellectual c ∧ firstCauseOf c q))
    (theological : ∀ c, higherIntellectual c → firstCauseOf c firstInquiry → c = god)
    : (higherIntellectual god ∧ firstCauseOf god firstInquiry) ∧ ¬ earlierHumanCounsel firstInquiry := by
  obtain ⟨c,intellect,origin⟩ := cause _ beginning
  have identity := theological c intellect origin
  exact ⟨⟨identity ▸ intellect,identity ▸ origin⟩,orderRule _ beginning⟩

end Aquinas.Prima
