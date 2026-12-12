import Scholasticism.Aquinas.SupplementKindsAndUnknownCircumstances

import Scholasticism.Aquinas.MoralGoodness
import Scholasticism.Aquinas.MoralDelightValue
import Scholasticism.Aquinas.FaithBlasphemy

namespace Aquinas.Supplement

/-- ST Suppl. 98.1, arg. 1 Dionysius on natural goods. -/
theorem desiring_life_and_knowledge_as_goods_does_not_yet_settle_the_goodness_of_the_deliberate_will
    (Kind : Type)
    (life : Kind)
    (naturallyDesired objectivelyGood orderedAct : Kind → Prop)
    (objectCase : naturallyDesired life ∧ objectivelyGood life)
    (bridge : ∀ k, naturallyDesired k → objectivelyGood k → orderedAct k)
    : orderedAct life := bridge _ objectCase.1 objectCase.2

/-- ST Suppl. 98.1, arg. 2 The aspect under which the will moves. -/
theorem willing_under_an_appearance_of_good_would_guarantee_rectitude_only_if_the_appearance_were_sufficient
    (Kind : Type)
    (willed appearsGood morallyRight : Kind → Prop)
    (aspect : ∀ k, willed k → appearsGood k)
    (inference : ∀ k, appearsGood k → morallyRight k)
    : ∀ k, willed k → morallyRight k := fun k h => inference _ (aspect _ h)

/-- ST Suppl. 98.1, arg. 3 The fate of civic habits. -/
theorem having_acquired_civic_virtue_in_life_yields_a_later_act_only_if_the_habit_both_remains_and_can_be_exercised
    (Kind : Type)
    (habit : Kind)
    (acquired persists active praiseworthy : Kind → Prop)
    (prior : acquired habit)
    (survival : ∀ h, acquired h → persists h)
    (exercise : ∀ h, persists h → active h)
    (act : ∀ h, active h → praiseworthy h)
    : praiseworthy habit := act _ (exercise _ (survival _ prior))

/-- ST Suppl. 98.1, s. c. 1 The scope of obstinacy. -/
theorem obstinacy_excludes_right_deliberate_choice_given_its_definition_as_fixation_away_from_the_end
    (Kind : Type)
    (fixed turned right : Kind → Prop)
    (obstinacy : ∀ k, fixed k → ¬ turned k)
    (measure : ∀ k, right k → turned k)
    : ∀ k, fixed k → ¬ right k := fun k f r => obstinacy _ f (measure _ r)

/-- ST Suppl. 98.1, s. c. 2 The contrary analogy. -/
theorem the_symmetry_of_the_two_final_states_yields_exclusion_only_if_the_analogy_preserves_the_absence_of_an_opposite_act
    (blessedContrary condemnedContrary : Prop)
    (fixedGood : ¬ blessedContrary)
    (symmetry : condemnedContrary → blessedContrary)
    : ¬ condemnedContrary := fun h => fixedGood (symmetry h)

/-- ST Suppl. 98.1, co. Natural and deliberative will. -/
theorem natural_goodness_of_inclination_and_failure_of_deliberate_order_to_the_end_can_coexist
    (Kind : Type)
    (choice : Kind)
    (naturallyInclined particularGood orderedToEnd goodWill : Kind → Prop)
    (nature : naturallyInclined choice)
    (objectCase : particularGood choice)
    (aversion : ¬ orderedToEnd choice)
    (rule : ∀ k, goodWill k → orderedToEnd k)
    : naturallyInclined choice ∧ particularGood choice ∧ ¬ goodWill choice := ⟨nature,willing_a_particular_good_does_not_ensure_an_ordered_deliberate_will _ _ _ _ _ objectCase aversion rule⟩

/-- ST Suppl. 98.1, ad 1 The limit on the Dionysian inference. -/
theorem a_naturally_fitting_object_can_be_chosen_under_a_defective_circumstance
    (Person Kind : Type)
    (choice : Person)
    (circumstance : Kind)
    (fitting goodWill : Person → Prop)
    (required observed : Person → Kind → Prop)
    (obj : fitting choice)
    (necessary : required choice circumstance)
    (failure : ¬ observed choice circumstance)
    (criterion : ∀ p k, goodWill p → required p k → observed p k)
    : fitting choice ∧ ¬ goodWill choice := Aquinas.MoralGoodness.circumstance_can_spoil_an_objectively_fitting_act fitting goodWill required observed choice circumstance obj necessary failure criterion

/-- ST Suppl. 98.1, ad 2 Mistaking good and apparent good. -/
theorem an_object_erroneously_apprehended_as_good_can_leave_the_deliberate_response_disordered
    (Person Kind : Type)
    (choice : Person)
    (object : Kind)
    (restsIn : Person → Kind → Prop)
    (apparent fitting : Kind → Prop)
    (ordered : Person → Prop)
    (appearance : apparent object)
    (errorCase : ¬ fitting object)
    (choiceTaken : restsIn choice object)
    (criterion : ∀ p k, ordered p → restsIn p k → fitting k)
    : apparent object ∧ ¬ ordered choice := Aquinas.MoralDelightValue.apparent_good_does_not_ensure_unqualified_goodness restsIn apparent fitting ordered choice object appearance errorCase choiceTaken criterion

/-- ST Suppl. 98.1, ad 3 Two answers about civic virtue. -/
theorem both_the_loss_of_a_civic_habit_and_the_blocking_of_its_exercise_exclude_the_proposed_active_volition
    (remains blocked exercises : Prop)
    (casesGiven : remains ∨ ¬ remains)
    (ifPresent : remains → blocked)
    (deprivation : ¬ remains → ¬ exercises)
    (inhibition : blocked → ¬ exercises)
    : ¬ exercises := casesGiven.elim (fun h => inhibition (ifPresent h)) deprivation

/-- ST Suppl. 98.2, arg. 1 Bernard on willing one’s iniquity. -/
theorem continued_approval_rules_out_repudiation_of_the_deed_under_its_original_description
    (Person : Type)
    (person : Person)
    (approves repudiates : Person → Prop)
    (bernard : approves person)
    (opposition : ∀ p, approves p → ¬ repudiates p)
    : ¬ repudiates person := opposition _ bernard

/-- ST Suppl. 98.2, arg. 2 A good wish concerning the past. -/
theorem wishing_an_act_undone_is_excluded_only_under_the_good_will_predicate_imputed_to_every_such_wish
    (wishUndone goodWill : Prop)
    (evaluation : wishUndone → goodWill)
    (state : ¬ goodWill)
    : ¬ wishUndone := fun h => state (evaluation h)

/-- ST Suppl. 98.2, arg. 3 Damascene’s comparison. -/
theorem the_irreversibility_analogy_excludes_a_regret_only_if_that_regret_reverses_the_original_choice
    (regrets reverses : Prop)
    (fixed : ¬ reverses)
    (bridge : regrets → reverses)
    : ¬ regrets := fun h => fixed (bridge h)

/-- ST Suppl. 98.2, arg. 4 The comparison with obstinacy in life. -/
theorem extending_lack_of_repudiation_with_increasing_obstinacy_does_not_yet_exclude_sorrow_over_a_consequence
    (earlier later : Nat)
    (repudiates : Nat → Prop)
    (rank : earlier ≤ later)
    (worldly : ¬ repudiates earlier)
    (persists : ∀ x y, x ≤ y → ¬ repudiates x → ¬ repudiates y)
    : ¬ repudiates later := persists _ _ rank worldly

/-- ST Suppl. 98.2, s. c. 1 The wording of Wisdom 5. -/
theorem wisdoms_inward_repentance_can_be_true_on_a_consequential_reading_of_its_term
    (Person : Type)
    (person : Person)
    (grieving namedRepentance : Person → Prop)
    (passage : grieving person)
    (reading : ∀ p, grieving p → namedRepentance p)
    : namedRepentance person := reading _ passage

/-- ST Suppl. 98.2, s. c. 2 Aristotle on the change of affect. -/
theorem successive_delight_and_grief_allow_the_change_of_affect_reported_in_the_ethics
    (Kind : Type)
    (before after : Kind)
    (delights grieves : Kind → Prop)
    (earlier : delights before ∧ ¬ grieves before)
    (later : grieves after)
    : before ≠ after ∧ (∃ t, grieves t) := ⟨fun h => earlier.2 (h ▸ later),⟨after,later⟩⟩

/-- ST Suppl. 98.2, co. Repentance in itself and by association. -/
theorem sorrow_about_a_penalty_can_coexist_with_continued_approval_of_the_fault_itself
    (Person : Type)
    (person : Person)
    (regrets approves rejectsAct : Person → Prop)
    (penalty : regrets person)
    (attachment : approves person)
    (excludes : ∀ p, approves p → ¬ rejectsAct p)
    : (regrets person ∧ ¬ rejectsAct person) ∧ ¬ (∀ p, regrets p → rejectsAct p) := ⟨⟨penalty,excludes _ attachment⟩,Aquinas.FaithBlasphemy.regret_for_a_penalty_does_not_entail_hatred_of_the_deed regrets approves rejectsAct person penalty attachment excludes⟩

/-- ST Suppl. 98.2, ad 1 The answer to Bernard. -/
theorem still_willing_the_wrong_and_refusing_its_penalty_are_two_distinct_attitudes
    (Kind : Type)
    (deed penalty : Kind)
    (willed : Kind → Prop)
    (attitudes : willed deed ∧ ¬ willed penalty)
    : deed ≠ penalty := fun h => attitudes.2 (h ▸ attitudes.1)

/-- ST Suppl. 98.2, ad 2 The reason for wishing the past otherwise. -/
theorem only_the_wish_grounded_in_the_faults_injustice_falls_under_this_good_will_rule
    (consequenceWish rejectsInjustice goodRepentance : Prop)
    (wish : consequenceWish ∧ ¬ rejectsInjustice)
    (requirement : goodRepentance → rejectsInjustice)
    : consequenceWish ∧ ¬ goodRepentance := ⟨wish.1,fun h => wish.2 (requirement h)⟩

/-- ST Suppl. 98.2, ad 3 Why there need be no reversal. -/
theorem regret_for_a_different_object_is_consistent_with_an_unchanged_evaluation_of_the_prior_choice
    (Kind : Type)
    (deed penalty : Kind)
    (earlier later : Kind → Prop)
    (continued : earlier deed ∧ later deed)
    (sequel : ¬ later penalty)
    : (earlier deed ↔ later deed) ∧ deed ≠ penalty := ⟨⟨fun _ => continued.2,fun _ => continued.1⟩,fun h => sequel (h ▸ continued.2)⟩

/-- ST Suppl. 98.2, ad 4 Augustine’s example of aversion to pain. -/
theorem continued_attraction_and_avoidance_because_of_a_penalty_can_coexist_in_the_worldly_example
    (Kind : Type)
    (caseAtHand : Kind)
    (deterred repudiates : Kind → Prop)
    (augustine : deterred caseAtHand ∧ ¬ repudiates caseAtHand)
    : ¬ (∀ k, deterred k → repudiates k) := fun h => augustine.2 (h _ augustine.1)

end Aquinas.Supplement
