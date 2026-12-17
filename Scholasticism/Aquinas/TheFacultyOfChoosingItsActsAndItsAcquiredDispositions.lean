import Scholasticism.Aquinas.TheSheepsJudgmentDeliberationAndTheLimitsOfControl

namespace Aquinas.Prima

/-- ST I. 83.2, arg. 1 Free judgment as the name of an act. -/
theorem what_ceases_at_the_end_of_an_act_of_judgment_cannot_be_the_enduring_power_for_such_judgments
    (Moment : Type)
    (judging asleep : Moment)
    (power act : Moment → Prop)
    (retains : ∀ t, power t)
    (judge : act judging)
    (rest : ¬ act asleep)
    : (power asleep ∧ ¬ act asleep) ∧ judging ≠ asleep ∧ ¬ (∀ t, power t ↔ act t) := by
  exact ⟨⟨retains _,rest⟩,fun e => rest (e ▸ judge),fun all => rest ((all _).1 (retains _))⟩

/-- ST I. 83.2, arg. 2 Two readings of faculty. -/
theorem attributing_facility_to_an_acquired_disposition_still_requires_another_premise_to_identify_facility_with_the_underlying_power
    (Person : Type)
    (practiced novice : Person)
    (capable atEase trained : Person → Prop)
    (capacity : capable practiced ∧ capable novice)
    (formed : trained practiced ∧ ¬ trained novice)
    (acquisition : ∀ p, atEase p ↔ trained p)
    : (atEase practiced ∧ ¬ atEase novice) ∧ ¬ (∀ p, capable p → atEase p) := by
  have x := (acquisition _).2 formed.1
  have y := fun h => formed.2 ((acquisition _).1 h)
  exact ⟨⟨x,y⟩,fun all => y (all _ capacity.2)⟩

/-- ST I. 83.2, arg. 2 Bernard’s description of consent. -/
theorem bernards_argument_from_consent_to_liberty_excludes_coerced_consent_without_classifying_it_as_an_acquired_habit
    (Act : Type)
    (forced : Act)
    (consents voluntary extorted : Act → Prop)
    (coercion : extorted forced)
    (inward : ∀ x, consents x → voluntary x)
    (opposition : ∀ x, extorted x → ¬ voluntary x)
    : ¬ consents forced ∧ (∀ x, consents x → ¬ extorted x) ∧ ¬ (∀ x, extorted x → consents x) := by
  have no : ¬ consents forced := fun h => opposition _ coercion (inward _ h)
  exact ⟨no,fun x h e => opposition x e (inward x h),fun all => no (all _ coercion)⟩

/-- ST I. 83.2, arg. 3 Augustine’s account of loss. -/
theorem bondage_after_a_voluntary_wrong_rules_out_independent_repair_without_excluding_the_power_which_was_misused
    (Person : Type)
    (captive : Person)
    (delivered bound ableForGood hasWill : Person → Prop)
    (prior : ¬ delivered captive)
    (enslaved : ∀ p, ¬ delivered p → bound p)
    (inability : ∀ p, bound p → ¬ ableForGood p)
    (retains : hasWill captive)
    : (hasWill captive ∧ ¬ ableForGood captive) ∧ ¬ (∀ p, hasWill p → ableForGood p) := by
  have n := (Lombard.the_power_for_righteous_action_cannot_be_claimed_as_independent_of_the_redeemers_release captive delivered bound ableForGood prior enslaved inability).1
  exact ⟨⟨retains,n⟩,fun all => n (all _ retains)⟩

/-- ST I. 83.2, s. c. Grace and its recipient. -/
theorem the_subject_that_receives_grace_and_chooses_well_with_its_aid_must_be_capable_before_the_good_exercise
    (Principle Gift : Type)
    (freedom : Principle)
    (grace : Gift)
    (habit : Gift → Prop)
    (receives : Principle → Gift → Prop)
    (faculty : Principle → Prop)
    (choosesWell : Principle → Prop)
    (gift : habit grace)
    (assisted : receives freedom grace)
    (subjectRule : ∀ x g, habit g → receives x g → faculty x)
    (goodUse : ∀ x, receives x grace → choosesWell x)
    : (faculty freedom ∧ choosesWell freedom) ∧ (∃ g, habit g ∧ receives freedom g) := by
  exact ⟨⟨subjectRule _ _ gift assisted,goodUse _ assisted⟩,⟨grace,gift,assisted⟩⟩

/-- ST I. 83.2, co. An act can have two kinds of principle. -/
theorem knowledge_and_the_capacity_to_understand_are_both_principles_of_an_act_without_being_identical
    (Moment : Type)
    (learning trained : Moment)
    (intellect science demonstrates : Moment → Prop)
    (present : ∀ t, intellect t)
    (before : ¬ science learning)
    (exercise : demonstrates trained)
    (needs : ∀ t, demonstrates t → science t)
    : (intellect trained ∧ science trained) ∧ (intellect learning ∧ ¬ science learning) ∧ learning ≠ trained := by
  have h := needs _ exercise
  exact ⟨⟨present _,h⟩,⟨present _,before⟩,fun e => before (e.symm ▸ h)⟩

/-- ST I. 83.2, co. The two forms of the habit hypothesis. -/
theorem neither_a_natural_settled_assent_nor_a_quality_gained_only_by_practice_can_be_necessary_for_every_free_choice
    (Case : Type)
    (deliberating untutored : Case)
    (free naturalHabit acquired : Case → Prop)
    (alternative : Case → Prop)
    (openCase : free deliberating ∧ alternative deliberating)
    (fixed : ∀ x, naturalHabit x → ¬ alternative x)
    (untrained : free untutored ∧ ¬ acquired untutored)
    : ¬ (∀ x, free x → naturalHabit x) ∧ ¬ (∀ x, free x → acquired x) := by
  exact ⟨fun all => fixed _ (all _ openCase.1) openCase.2,fun all => untrained.2 (all _ untrained.1)⟩

/-- ST I. 83.2, co. The second argument from moral quality. -/
theorem the_same_capacity_can_be_exercised_temperately_or_intemperately_while_the_habits_qualify_those_exercises_differently
    (Principle Act : Type)
    (choice : Principle)
    (temperate intemperate : Act)
    (faculty habit fixesQuality openQuality : Principle → Prop)
    (exercises : Principle → Act → Prop)
    (good : Act → Prop)
    (division : faculty choice ∨ habit choice)
    (disposition : ∀ h, habit h → fixesQuality h)
    (actual : exercises choice temperate ∧ exercises choice intemperate)
    (opposition : good temperate ∧ ¬ good intemperate)
    (openness : ∀ p x y, exercises p x → exercises p y → good x → ¬ good y → openQuality p)
    (contrast : ∀ p, openQuality p → ¬ fixesQuality p)
    : faculty choice ∧ ¬ habit choice ∧ temperate ≠ intemperate := by
  have o := openness _ _ _ actual.1 actual.2 opposition.1 opposition.2
  have power := free_choice_is_a_power_and_can_be_exercised_badly Principle choice faculty habit fixesQuality openQuality division disposition o contrast
  exact ⟨power,fun h => contrast _ o (disposition _ h),fun e => opposition.2 (e ▸ opposition.1)⟩

/-- ST I. 83.2, ad 1 Why the name persists. -/
theorem a_power_named_from_a_judgment_can_still_be_present_between_two_exercises
    (Moment : Type)
    (waking resting : Moment)
    (possesses judges : Moment → Prop)
    (retains : ∀ t, possesses t)
    (active : judges waking)
    (inactive : ¬ judges resting)
    : (∃ t, possesses t ∧ judges t) ∧ (∃ t, possesses t ∧ ¬ judges t) ∧ ¬ (∀ t, possesses t → judges t) := by
  exact ⟨⟨waking,retains _,active⟩,⟨resting,retains _,inactive⟩,fun all => inactive (all _ (retains _))⟩

/-- ST I. 83.2, ad 2 Habitus as a relation to activity. -/
theorem a_power_and_an_acquired_habit_can_each_relate_the_subject_to_an_act_under_distinct_conditions
    (Person : Type)
    (learner : Person)
    (power habit canAct determinedAptitude : Person → Prop)
    (capable : power learner)
    (formation : ¬ determinedAptitude learner)
    (potential : ∀ p, power p → canAct p)
    (qualified : ∀ p, habit p → determinedAptitude p)
    : (canAct learner ∧ ¬ habit learner) ∧ ¬ (∀ p, power p → habit p) := by
  have n := fun h => formation (qualified _ h)
  exact ⟨⟨potential _ capable,n⟩,fun all => n (all _ capable)⟩

/-- ST I. 83.2, ad 3 Three liberties and the effect of sin. -/
theorem loss_of_freedom_from_fault_and_misery_is_compatible_with_retention_of_the_natural_power_without_coercion
    (State Faculty : Type)
    (fallen healed : State)
    (faculty : State → Faculty)
    (effective uncoerced freeOfMisery : State → Prop)
    (same : faculty fallen = faculty healed)
    (bondage : ¬ effective fallen)
    (repaired : effective healed)
    (natural : uncoerced fallen)
    (penalty : ¬ freeOfMisery fallen)
    : (uncoerced fallen ∧ ¬ effective fallen ∧ ¬ freeOfMisery fallen) ∧ fallen ≠ healed ∧ ¬ (∀ x y, faculty x = faculty y → (effective x ↔ effective y)) := by
  have h := Lombard.restoration_can_change_the_wills_power_for_good_while_preserving_the_same_faculty fallen healed faculty effective same bondage repaired
  exact ⟨⟨natural,bondage,penalty⟩,h⟩

end Aquinas.Prima
