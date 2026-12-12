import Scholasticism.Aquinas.UniversalCausalityAndTheScopeOfSalvation

namespace Aquinas.Prima

/-- ST I. 19.7, arg. 1 The grief of the flood narrative. -/
theorem a_literal_attribution_of_regret_to_god_would_entail_a_reversal_if_all_regret_revised_its_intention
    (Kind : Type)
    (god : Kind)
    (calledRegretful internallyRegrets changesIntention : Kind → Prop)
    (genesis : calledRegretful god)
    (literal : ∀ p, calledRegretful p → internallyRegrets p)
    (reversal : ∀ p, internallyRegrets p → changesIntention p)
    : changesIntention god := reversal _ (literal _ genesis)

/-- ST I. 19.7, arg. 2 Jeremiah at the potter’s house. -/
theorem the_threat_to_a_nation_and_its_repentance_imply_a_change_of_intention_only_on_an_unconditional_reading
    (Kind : Type)
    (nation : Kind)
    (threatened repents destroyedFirstIntention sparedLater : Kind → Prop)
    (word : threatened nation ∧ repents nation)
    (absoluteThreat : ∀ p, threatened p → destroyedFirstIntention p)
    (promise : ∀ p, repents p → sparedLater p)
    : destroyedFirstIntention nation ∧ sparedLater nation := ⟨absoluteThreat _ word.1,promise _ word.2⟩

/-- ST I. 19.7, arg. 3 Successive legal observances. -/
theorem opposite_ordinances_at_different_dates_refute_only_an_unchanging_content_without_dates
    (Kind : Type)
    (before after : Kind)
    (requiresObservance : Kind → Prop)
    (earlier : requiresObservance before)
    (later : ¬ requiresObservance after)
    : ¬ (∀ t v, requiresObservance t ↔ requiresObservance v) := fun h => later ((h _ _).1 earlier)

/-- ST I. 19.7, arg. 4 Possible opposites. -/
theorem a_spatial_analogy_transfers_mutability_to_choice_only_if_opposite_possibilities_are_successive_states
    (Kind : Type)
    (actual alternative : Kind)
    (chooses : Kind → Prop)
    (changes : Prop)
    (choice : chooses actual ∧ ¬ chooses alternative)
    (transfer : (∃ a b, chooses a ∧ ¬ chooses b) → changes)
    : changes := transfer ⟨actual,alternative,choice⟩

/-- ST I. 19.7, s. c. Balaam’s oracle in Numbers. -/
theorem balaams_answer_to_balak_denies_that_the_blessing_can_be_reversed_at_a_human_request
    (Kind : Type)
    (israel : Kind)
    (blessed blessingMaintained convertedToCurse : Kind → Prop)
    (balaam : blessed israel)
    (promise : ∀ x, blessed x → blessingMaintained x)
    (opposition : ∀ x, blessingMaintained x → ¬ convertedToCurse x)
    : blessingMaintained israel ∧ ¬ convertedToCurse israel := ⟨promise _ balaam,opposition _ (promise _ balaam)⟩

/-- ST I. 19.7, co. What explains a change of will?. -/
theorem a_new_volition_requires_a_change_in_the_good_for_the_agent_or_a_change_in_appraisal
    (Kind : Type)
    (god : Kind)
    (changesWill goodChanges appraisalChanges : Kind → Prop)
    (division : ∀ p, changesWill p → goodChanges p ∨ appraisalChanges p)
    (stability : ¬ goodChanges god)
    (knowledge : ¬ appraisalChanges god)
    : ¬ changesWill god := unchanging_good_and_knowledge_exclude_change_of_will Kind god changesWill goodChanges appraisalChanges division stability knowledge

/-- ST I. 19.7, co. Change in a plan and change specified by a plan. -/
theorem one_schedule_can_intend_the_presence_of_a_state_at_one_date_and_its_absence_at_another
    (Person Kind : Type)
    (earlier later : Kind)
    (firstPlan laterPlan : Kind → Person)
    (onePlan : firstPlan = laterPlan)
    (changeInThings : firstPlan earlier ≠ firstPlan later)
    : (∀ t, firstPlan t = laterPlan t) ∧ laterPlan earlier ≠ laterPlan later := ⟨fun t => congrFun onePlan t,onePlan ▸ changeInThings⟩

/-- ST I. 19.7, ad 1 One intention to make and later remove. -/
theorem the_destruction_of_an_earlier_work_can_execute_a_single_plan_without_forming_a_new_intention
    (Person Kind : Type)
    (earlier later : Kind)
    (firstPlan laterPlan : Kind → Person)
    (present removed : Person)
    (same : firstPlan = laterPlan)
    (creation : firstPlan earlier = present)
    (removal : firstPlan later = removed)
    (opposed : present ≠ removed)
    : laterPlan earlier ≠ laterPlan later ∧ firstPlan = laterPlan := by
  have e : firstPlan earlier ≠ firstPlan later := fun h => opposed (creation.symm.trans (h.trans removal))
  have r := one_schedule_can_intend_the_presence_of_a_state_at_one_date_and_its_absence_at_another Person Kind earlier later firstPlan laterPlan same e
  exact ⟨r.2,same⟩

/-- ST I. 19.7, ad 2 Lazarus and the scope of a prediction. -/
theorem a_forecast_from_lesser_causes_and_a_prediction_from_the_first_cause_can_have_different_contents
    (Kind : Type)
    (returnToLife : Kind)
    (lowerPowers divineAction realized : Kind → Prop)
    (ordinary : ¬ lowerPowers returnToLife)
    (intervention : divineAction returnToLife)
    (efficacy : ∀ x, divineAction x → realized x)
    : realized returnToLife ∧ ¬ (∀ x, realized x → lowerPowers x) := ⟨efficacy _ intervention,fun h => ordinary (h _ (efficacy _ intervention))⟩

/-- ST I. 19.7, ad 2 Fifteen years in Hezekiah’s life. -/
theorem the_fifteen_year_extension_in_hezekiahs_case_can_change_a_pronounced_term_without_extending_the_eternal_foreknowledge
    (announced foreknown finalTerm : Nat)
    (addition : finalTerm = announced + 15)
    (counsel : foreknown = finalTerm)
    : announced < foreknown ∧ finalTerm = foreknown ∧ finalTerm - announced = 15 := by omega

/-- ST I. 19.7, ad 3 Dated precepts in an enduring plan. -/
theorem the_difference_between_two_dated_precepts_can_be_entailed_by_one_invariant_rule
    (Person Kind : Type)
    (before after : Kind)
    (firstPlan nextPlan : Kind → Person)
    (same : firstPlan = nextPlan)
    (opposite : firstPlan before ≠ firstPlan after)
    : (∀ t, firstPlan t = nextPlan t) ∧ nextPlan before ≠ nextPlan after := one_schedule_can_intend_the_presence_of_a_state_at_one_date_and_its_absence_at_another Person Kind before after firstPlan nextPlan same opposite

/-- ST I. 19.7, ad 4 The fourth reply uses conditional necessity. -/
theorem immutability_gives_constancy_within_the_actual_choice_without_excluding_other_possible_orders
    (Person Kind : Type)
    (actual alternative : Person)
    (now : Kind)
    (wills : Person → Kind → Prop)
    (choice : wills actual now)
    (permanence : ∀ w t v, wills w t → wills w v)
    (omission : ¬ wills alternative now)
    : (∀ t, wills actual t) ∧ ¬ (∀ w, wills w now) := given_an_immutable_choice_a_work_remains_willed_throughout_its_order_even_if_another_order_omits_it Person Kind actual alternative now wills choice permanence omission

end Aquinas.Prima
