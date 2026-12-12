import Scholasticism.Aquinas.ThePossibleObjectOfAnActivePower

namespace Aquinas.Prima

/-- ST I. 25.4, arg. 1 The proposed comparison of difficulties. -/
theorem restoring_sight_implies_undoing_a_past_run_only_under_the_proposed_ordering_of_impossibilities
    (Kind : Type)
    (restoreSight undoRun : Kind)
    (difficulty : Kind → Nat)
    (reachable : Kind → Prop)
    (miracle : reachable restoreSight)
    (comparative : difficulty undoRun ≤ difficulty restoreSight)
    (monotonic : ∀ x y, reachable y → difficulty x ≤ difficulty y → reachable x)
    : reachable undoRun := monotonic _ _ miracle comparative

/-- ST I. 25.4, arg. 2 What could be done before Socrates ran. -/
theorem transferring_preventability_to_retrospective_erasure_requires_identifying_the_two_objects_of_power
    (Person Kind : Type)
    (earlier later : Person)
    (prevent erase : Kind)
    (available : Person → Kind → Prop)
    (constant : ∀ d, available earlier d ↔ available later d)
    (priorAlternative : available earlier prevent)
    (identification : prevent = erase)
    : available later prevent ∧ available later erase := by
  have h := (constant _).mp priorAlternative
  exact ⟨h,identification ▸ h⟩

/-- ST I. 25.4, arg. 3 The greater virtue and restoration. -/
theorem ranking_charity_above_virginity_entails_erasure_only_if_repairing_a_state_restores_its_entire_history
    (Kind : Type)
    (charity virginity : Kind)
    (rank : Kind → Nat)
    (restorable lossErasable : Kind → Prop)
    (higher : rank virginity ≤ rank charity)
    (restored : restorable charity)
    (downward : ∀ s t, rank s ≤ rank t → restorable t → restorable s)
    (historical : ∀ s, restorable s → lossErasable s)
    : restorable virginity ∧ lossErasable virginity := by
  have v := downward _ _ higher restored
  exact ⟨v,historical _ v⟩

/-- ST I. 25.4, s. c. Jerome’s counsel to Eustochium. -/
theorem remission_of_a_penalty_and_the_absence_of_a_prior_fall_have_distinct_conditions_in_jeromes_exhortation
    (Kind : Type)
    (fall : Kind)
    (occurred pardonable historyCanExclude : Kind → Prop)
    (past : occurred fall)
    (remissible : pardonable fall)
    (preservation : ∀ e, historyCanExclude e → ¬ occurred e)
    : (pardonable fall ∧ ¬ historyCanExclude fall) ∧ (∀ e, occurred e → ¬ historyCanExclude e) := ⟨⟨remissible,fun h => preservation _ h past⟩,fun _ h r => preservation _ r h⟩

/-- ST I. 25.4, co. What it would mean for the same past to be undone. -/
theorem in_every_history_sharing_the_actual_past_a_past_occurrence_remains_true_and_its_negation_is_unrealizable
    (Person Kind : Type)
    (actual : Person)
    (run : Kind)
    (occurred : Person → Kind → Prop)
    (samePast : Person → Person → Prop)
    (fact : occurred actual run)
    (history : ∀ w v e, samePast w v → occurred w e → occurred v e)
    : (¬ (∃ v, samePast actual v ∧ ¬ occurred v run)) ∧ (∀ v, (¬ occurred v run) → ¬ samePast actual v) := by
  have h := a_fixed_past_event_cannot_be_unhappened Person Kind actual run occurred samePast fact history
  exact ⟨h,fun v n s => h ⟨v,s,n⟩⟩

/-- ST I. 25.4, ad 1 Two different meanings of impossible. -/
theorem successive_life_and_death_are_consistent_while_conflicting_descriptions_of_the_same_past_condition_are_not
    (Person Kind : Type)
    (restored : Person)
    (before after : Kind)
    (living ran : Person → Kind → Prop)
    (sequence : ¬ living restored before ∧ living restored after)
    : (∃ p, ¬ living p before ∧ living p after) ∧ before ≠ after ∧ ¬ (∃ p t, ran p t ∧ ¬ ran p t) := by
  refine ⟨⟨_,sequence⟩,?_,?_⟩
  · intro e
    exact sequence.1 (e.symm ▸ sequence.2)
  · rintro ⟨p,t,y,n⟩
    exact n y

/-- ST I. 25.4, ad 2 What remains the same as the time passes. -/
theorem a_fixed_power_can_cover_the_same_event_under_two_tenses_while_the_opportunity_to_prevent_it_expires
    (Kind : Type)
    (futureWords pastWords event earlier later : Kind)
    (names power : Kind → Kind)
    (occurs alreadyFixed canPrevent : Kind → Prop)
    (future : names futureWords = event)
    (past : names pastWords = event)
    (tenses : futureWords ≠ pastWords)
    (beforeRun : canPrevent earlier)
    (afterRun : occurs later)
    (fixedPast : ∀ t, occurs t → alreadyFixed t)
    (opportunity : ∀ t, alreadyFixed t → ¬ canPrevent t)
    : power (names futureWords) = power (names pastWords) ∧ (canPrevent earlier ∧ ¬ canPrevent later) ∧ earlier ≠ later := by
  have same := Lombard.the_same_resurrection_under_different_tenses_has_one_object_of_power futureWords pastWords event names power future past tenses
  have n := opportunity _ (fixedPast _ afterRun)
  exact ⟨same.2,⟨beforeRun,n⟩,fun h => n (h ▸ beforeRun)⟩

/-- ST I. 25.4, ad 3 The restoration of charity. -/
theorem a_restored_present_condition_does_not_imply_an_uninterrupted_history_of_possessing_it
    (Kind : Type)
    (earlier later : Kind)
    (charity : Kind → Prop)
    (loss : ¬ charity earlier)
    (restoration : charity later)
    : (charity later ∧ ¬ (∀ t, charity t)) ∧ earlier ≠ later := ⟨⟨restoration,fun r => loss (r _)⟩,fun e => loss (e.symm ▸ restoration)⟩

end Aquinas.Prima
