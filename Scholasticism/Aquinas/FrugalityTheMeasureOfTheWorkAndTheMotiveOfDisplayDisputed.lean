import Scholasticism.Aquinas.MoralFearEffects
import Scholasticism.Aquinas.OrderOfEnds
import Scholasticism.Aquinas.TheCostOfAWorkTheMeansOfItsMakerAndTheAffinityWithFortitudeDisputed

namespace Aquinas.FrugalityTheMeasureOfTheWorkAndTheMotiveOfDisplayDisputed

/-- II-II.135.1, arg. 1. The objection observes that the liberal and magnificent person can perform small acts. A modest outlay that meets its own work’s requirement refutes classification of every small outlay as deficient. -/
theorem fitting_work_on_a_small_scale_prevents_the_quantity_alone_from_classifying_a_choice_as_mean
    (cost ordinary due : Nat)
    (small : cost < ordinary)
    (adequate : cost = due) :
    cost < ordinary ∧ ¬ cost < due := by omega

/-- II-II.135.1, arg. 2. The objector invokes Dionysius on the human good and Aristotle on careful reckoning. The inference from exact calculation to praise presupposes that exactness in a means guarantees the order of the end. -/
theorem careful_calculation_would_establish_moral_goodness_only_if_reason_were_used_for_a_fitting_end
    {A : Type}
    (calculatesCarefully choosesDueEnd praiseworthy : A → Prop)
    (accounting : A)
    (care : calculatesCarefully accounting)
    (transfer : ∀ a, calculatesCarefully a → choosesDueEnd a)
    (norm : ∀ a, choosesDueEnd a → praiseworthy a) :
    praiseworthy accounting := norm accounting (transfer accounting care)

/-- II-II.135.1, arg. 3. The objection treats sorrow in spending as proper to avarice and uses the same sign in meanness to deny distinction. This depends on identifying all habits with the same sign. -/
theorem the_reluctance_to_spend_shared_with_illiberality_would_identify_the_vices_only_under_a_uniqueness_rule
    {V : Type}
    (slowToSpend : V → Prop)
    (illiberality meanness : V)
    (common : slowToSpend illiberality ∧ slowToSpend meanness)
    (soleHabit : ∀ v w, slowToSpend v → slowToSpend w → v = w) :
    illiberality = meanness := soleHabit illiberality meanness common.1 common.2

/-- II-II.135.1, s. c.. Aristotle lists a distinct vice opposed to magnificence. Aquinas’s answer explains it by the chosen end. Applying the rule from I–II.1.3 to a choice for the due excellence of the work and one that sacrifices the work for a saving gives opposed evaluations in this respect. -/
theorem opposed_ends_in_arranging_expenditure_differentiate_the_acts_with_respect_to_praise_or_blame
    {A G : Type}
    (properWork savingFirst : A)
    (endOf : A → G)
    (goodGoal badGoal : G → Prop)
    (praisedByEnd blamedByEnd : A → Prop)
    (rightRule : ∀ a, praisedByEnd a ↔ goodGoal (endOf a))
    (wrongRule : ∀ a, blamedByEnd a ↔ badGoal (endOf a))
    (opposition : ∀ g, badGoal g → ¬ goodGoal g)
    (work : goodGoal (endOf properWork))
    (saving : badGoal (endOf savingFirst)) :
    praisedByEnd properWork ∧ blamedByEnd savingFirst ∧ properWork ≠ savingFirst := Aquinas.OrderOfEnds.opposed_evaluations_from_the_intended_end_distinguish_the_work_in_that_respect properWork savingFirst endOf goodGoal badGoal praisedByEnd blamedByEnd rightRule wrongRule opposition work saving

theorem one_outlay_can_satisfy_the_smaller_work_and_fall_short_of_another_work : ∃ cost smallNeed largeNeed : Nat, smallNeed ≤ cost ∧ cost < largeNeed :=
  Aquinas.ScaleAndProportion.the_same_expense_can_be_adequate_for_one_work_and_deficient_for_another

/-- II-II.135.1, ad 2. The reply appeals to Aristotle’s claim that fear prompts deliberation. The earlier analysis of fear demonstrates how a person can seek counsel and still judge badly by exaggerating the importance of a small loss. -/
theorem fear_of_losing_money_can_prompt_diligent_calculation_while_distorting_the_choice_of_what_the_work_deserves
    {P : Type}
    (fears regardsAsGrave calculates exaggerates judgesAccurately : P → Prop)
    (spender : P)
    (fear : fears spender)
    (gravity : ∀ p, fears p → regardsAsGrave p)
    (attention : ∀ p, regardsAsGrave p → calculates p)
    (exaggeration : exaggerates spender)
    (distortion : ∀ p, exaggerates p → ¬ judgesAccurately p) :
    calculates spender ∧ ¬ judgesAccurately spender := Aquinas.MoralFearEffects.seeking_counsel_and_judging_well fears regardsAsGrave calculates exaggerates judgesAccurately spender fear gravity attention exaggeration distortion

/-- II-II.135.1, ad 3. The reply locates a common reluctance in both vices. Its narrower matter of great expenditure, more difficult in itself, gives Aquinas his reason for assessing meanness more mildly than ordinary illiberality. The comparison takes his assessment principle as a premise. -/
theorem reluctance_in_ordinary_and_great_outlays_can_be_shared_while_their_objects_differ_in_difficulty
    {V : Type}
    (reluctant restrictedToDifficult : V → Prop)
    (lessBlameworthy : V → V → Prop)
    (meanness illiberality : V)
    (common : reluctant meanness ∧ reluctant illiberality)
    (greaterDifficulty : restrictedToDifficult meanness)
    (ordinary : ¬ restrictedToDifficult illiberality)
    (principle : ∀ v w, reluctant v → reluctant w → restrictedToDifficult v → ¬ restrictedToDifficult w → lessBlameworthy v w) :
    lessBlameworthy meanness illiberality := principle meanness illiberality common.1 common.2 greaterDifficulty ordinary

/-- II-II.135.2, arg. 1. The objector puts magnificence opposite meanness simply by the words great and small. A large work may require exactly what is spent and so be neither an excess nor a deficiency in its budget. -/
theorem a_large_work_is_the_opposite_of_a_small_work_under_a_different_comparison_from_excess_and_defect_of_cost
    (cost due ordinary : Nat)
    (great : ordinary < cost)
    (proportional : cost = due) :
    ordinary < cost ∧ (¬ cost < due ∧ ¬ due < cost) := Aquinas.TheCraftOfMakingAndTheMoralChoiceOfAWorkDisputed.a_large_expenditure_can_fulfil_the_rational_mean_when_it_equals_what_the_work_calls_for cost due ordinary great proportional

/-- II-II.135.2, arg. 2. The objection identifies the person who overspends in one case and underspends in another. With the same sum set against distinct requirements, both observations can hold and the requirements must differ. -/
theorem overspending_on_one_work_and_underspending_on_another_do_not_amount_to_both_excesses_on_the_same_work
    (cost firstNeed otherNeed : Nat)
    (overspends : firstNeed < cost)
    (underspends : cost < otherNeed) :
    firstNeed < otherNeed ∧ firstNeed ≠ otherNeed := by omega

/-- II-II.135.2, arg. 3. The objection notes that an ostentatious spender can desire vainglory. The immediate disorder and the further motive would be incompatible only under an additional exclusivity assumption. -/
theorem an_end_of_public_display_would_exclude_a_vice_of_expenditure_only_if_the_further_end_exhausted_the_act_description
    {A : Type}
    (seeksDisplay exceedsMeasure : A → Prop)
    (expense : A)
    (aristotle : seeksDisplay expense)
    (exclusivity : ∀ a, seeksDisplay a → ¬ exceedsMeasure a) :
    ¬ exceedsMeasure expense := exclusivity expense aristotle

/-- II-II.135.2, s. c.. The contrary cites Aristotle’s positioning of magnificence between vices. With the same due sum fixed, a shortfall rules out an excess in the very same outlay. -/
theorem the_aristotelian_mean_admits_distinct_excess_and_defect_for_one_due_expenditure
    (cost due : Nat)
    (tooLittle : cost < due) :
    ¬ due < cost := Aquinas.ScaleAndProportion.deficient_and_wasteful_expense_are_opposite_relative_to_one_measure cost due tooLittle

theorem excessive_cost_for_a_work_can_belong_to_a_smaller_project_than_a_proportionate_outlay_for_a_great_one : ∃ small great spentOnSmall spentOnGreat : Nat, small < great ∧ small < spentOnSmall ∧ spentOnGreat = great := ⟨2,8,4,8,by decide⟩

theorem a_spender_can_exceed_the_due_cost_on_display_and_leave_the_great_work_underprovided : ∃ displayDue workDue displayPaid workPaid : Nat, displayDue < displayPaid ∧ workPaid < workDue ∧ displayDue + workDue = displayPaid + workPaid := ⟨2,8,5,5,by decide⟩

/-- II-II.135.2, ad 3. The reply classifies the act by the measure it exceeds while allowing its further pursuit of reputation. The earlier rule for direction to a capital end preserves this difference in species. -/
theorem an_outlay_can_take_its_formal_disorder_from_excessive_cost_while_serving_the_end_of_vainglory
    {V K : Type}
    (species : V → K)
    (forEndOf serves : V → V → Prop)
    (excess vainglory : V)
    (purpose : forEndOf excess vainglory)
    (order : ∀ v w, forEndOf v w → serves v w)
    (distinction : species excess ≠ species vainglory) :
    serves excess vainglory ∧ species excess ≠ species vainglory := Aquinas.CapitalVicesAndTheRelationshipBetweenGregorysAndIsidoresListsDisputed.a_fault_may_be_directed_toward_another_vices_end_while_remaining_distinct_in_species species forEndOf serves excess vainglory purpose order distinction

end Aquinas.FrugalityTheMeasureOfTheWorkAndTheMotiveOfDisplayDisputed
