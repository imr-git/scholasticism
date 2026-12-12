import Scholasticism.Aquinas.TheOrderOfSuggestionDesireBeliefAndActionInGenesisDisputed

namespace Aquinas.TheFirstFallTwoKindsOfGravityAndTheTwoObjectsOfDeceptionDisputed

/-- II-II.163.3, arg. 1. Augustine connects grave iniquity with the ease of avoiding it in the original state. The objection would infer greatest gravity by kind. The article’s established distinction shows why an additional comparison is required. -/
theorem augustines_argument_from_ease_of_avoiding_sin_ranks_the_condition_of_the_person
    {A : Type}
    (maximalCircumstance maximalKind : A → Prop)
    (fall : A)
    (integrity : maximalCircumstance fall)
    (greaterKind : ¬ maximalKind fall) :
    ¬ (∀ a, maximalCircumstance a → maximalKind a) := Aquinas.FirstFaultAndPride.exceptional_gravity_by_circumstance_does_not_imply_maximum_gravity_by_kind maximalCircumstance maximalKind fall integrity greaterKind

/-- II-II.163.3, arg. 2. Romans 5 links death with the first fault. If the gravest penalty always identifies the gravest kind of act the inference follows. Aquinas disputes that proportionality when the loss is that of an original condition. -/
theorem the_inference_from_universal_mortality_to_a_maximum_by_kind_requires_a_penalty_proportionate_under_that_very_measure
    {A : Type}
    (largestConsequence gravestKind : A → Prop)
    (fall : A)
    (romans : largestConsequence fall) :
    (∀ a, largestConsequence a → gravestKind a) → gravestKind fall := fun h => h fall romans

theorem being_first_in_a_history_does_not_by_itself_make_the_first_event_the_largest_by_kind :
    ∃ time gravity : Bool → Nat, time false < time true ∧ gravity false < gravity true :=
  ⟨fun later => if later then 1 else 0, fun later => if later then 3 else 2, by decide⟩

/-- II-II.163.3, s. c.. Origen supplies a rule about descent from a high state. A required intervening stage rules out arrival at the lowest stage in one step. This conditional models the contrary, which precedes Aquinas’s independent distinction of gravity. -/
theorem origens_description_of_descent_by_degrees_excludes_the_lowest_stage_as_the_immediate_successor_if_an_intermediate_stage_is_required
    {S : Type}
    (advance : S → S)
    (top middle bottom : S)
    (transition : advance top = middle)
    (intervening : middle ≠ bottom) :
    advance top ≠ bottom := fun h => intervening (transition.symm.trans h)

/-- II-II.163.3, ad 1. The reply confines Augustine’s reasoning to the circumstance of the agent. A maximal circumstance and a kind exceeded by another offense give the precise counterexample to a transfer across the two measures. -/
theorem a_circumstance_of_unusual_ease_can_aggravate_a_fault_without_settling_the_ranking_of_its_species
    {A : Type}
    (maximalCircumstance maximalKind : A → Prop)
    (firstAct : A)
    (ease : maximalCircumstance firstAct)
    (gravity : ¬ maximalKind firstAct) :
    ¬ (∀ a, maximalCircumstance a → maximalKind a) := Aquinas.FirstFaultAndPride.exceptional_gravity_by_circumstance_does_not_imply_maximum_gravity_by_kind maximalCircumstance maximalKind firstAct ease gravity

/-- II-II.163.3, ad 2. Aquinas interprets the magnitude of the penalty by the loss of the first state. In his historical account, the dependence of human integrity on that state transmits the consequence. This gives a causal route to a large consequence without ranking the species highest. -/
theorem losing_original_integrity_can_explain_a_consequence_that_extends_beyond_the_particular_kind_of_act
    {A : Type}
    (interruptsState removesIntegrity affectsNature greatestKind : A → Prop)
    (fall : A)
    (breach : interruptsState fall)
    (gift : ∀ a, interruptsState a → removesIntegrity a)
    (effect : ∀ a, removesIntegrity a → affectsNature a)
    (measure : ¬ greatestKind fall) :
    ∃ a, affectsNature a ∧ ¬ greatestKind a := ⟨fall,effect _ (gift _ breach),measure⟩

/-- II-II.163.3, ad 3. The reply allows the rule in a series ordered through itself and says that one ordinary fault only accidentally follows another. A chronological predecessor in an accidental succession supplies no qualifying instance of the rule. -/
theorem the_rule_from_a_per_se_order_has_no_instance_until_the_sequence_of_faults_is_shown_to_have_that_order
    {A : Type}
    (chronological intrinsic : A → A → Prop)
    (first later : A)
    (sequence : chronological first later)
    (accidental : ¬ intrinsic first later) :
    ¬ (∀ a b, chronological a b → intrinsic a b) := fun h => accidental (h _ _ sequence)

/-- II-II.163.4, arg. 1. The objector reads First Timothy alongside Luke 12 on knowing a command. Lombard II.22 distinguishes knowing the precept from misjudging the promise. The error alone cannot support an excuse for ignorance of that very precept. -/
theorem a_known_command_and_an_error_about_the_serpents_promise_pertain_to_different_questions_of_ignorance
    {P C : Type}
    (eve : P)
    (command promise : C)
    (knows misjudges excused : P → C → Prop)
    (known : knows eve command)
    (error : misjudges eve promise)
    (requirement : ∀ p c, excused p c → ¬ knows p c) :
    misjudges eve promise ∧ ¬ excused eve command := Lombard.a_known_precept_blocks_an_excuse_for_ignorance_of_that_precept eve command promise knows misjudges excused known error requirement

/-- II-II.163.4, arg. 2. The argument attributed to Augustine assigns a greater exemplary duty to the husband. Given this historical premise and a common offense, one can derive an aggravating circumstance for Adam. The logical conclusion here is conditional upon that premise. -/
theorem the_historical_argument_from_office_applies_a_duty_premise_to_one_respect_of_the_comparison
    {P : Type}
    (hasGreaterDuty breached aggravatedByOffice : P → Prop)
    (adam : P)
    (office : hasGreaterDuty adam)
    (act : breached adam)
    (ruleOfResponsibility : ∀ p, hasGreaterDuty p → breached p → aggravatedByOffice p) :
    aggravatedByOffice adam := ruleOfResponsibility _ office act

/-- II-II.163.4, arg. 3. The objection argues from Adam’s thought of mercy to the fault of presumption against the Holy Spirit. The earlier question expressly mentioned the Master’s example. It made visible the identification needed to classify hope of pardon in this way. -/
theorem calling_adams_expectation_presumption_requires_identifying_every_hope_of_easy_pardon_with_the_fault
    {A : Type}
    (expectsPardon mitigates presumptuous : A → Prop)
    (caseOfAdam : A)
    (sentences : expectsPardon caseOfAdam ∧ mitigates caseOfAdam)
    (transfer : ∀ a, expectsPardon a → presumptuous a) :
    ∃ a, presumptuous a ∧ mitigates a := Aquinas.PresumptionAndRightExpectationDisputed.the_lombard_objection_requires_equating_every_hope_of_pardon_with_presumption expectsPardon mitigates presumptuous caseOfAdam sentences transfer

/-- II-II.163.4, s. c.. The contrary infers a comparison from the penalties in Genesis 3. Lombard II.22 c.4 §5 makes the same inference. The comparative reading of the penalties and the rule relating them to fault are explicit historical premises. -/
theorem the_argument_from_eves_greater_penalty_to_greater_fault_requires_the_penalties_to_order_faults_in_the_respect_compared
    {P : Type}
    (moreSeverelyPunished graverInRespect : P → P → Prop)
    (eve adam : P)
    (genesisReading : moreSeverelyPunished eve adam)
    (proportional : ∀ p q, moreSeverelyPunished p q → graverInRespect p q) :
    graverInRespect eve adam := proportional _ _ genesisReading

/-- II-II.163.4, ad 1. The reply understands Eve’s error as following an earlier proud elevation and then increasing it. A rule excusing antecedent involuntary ignorance does not cover an error whose source is itself willed. This treats the narrative premises as Aquinas’s reading. -/
theorem an_error_arising_from_an_antecedent_disordered_desire_does_not_have_the_same_excusing_force_as_an_involuntary_ignorance
    {E : Type}
    (fromWilledDesire antecedentInvoluntary excusedOnThatGround : E → Prop)
    (belief : E)
    (history : fromWilledDesire belief)
    (incompatibility : ∀ e, fromWilledDesire e → ¬ antecedentInvoluntary e)
    (ground : ∀ e, excusedOnThatGround e → antecedentInvoluntary e) :
    ¬ excusedOnThatGround belief := fun h => incompatibility _ history (ground _ h)

/-- II-II.163.4, ad 2. The reply confines the argument from the persons’ assigned condition to that circumstance. Lombard’s discussion of Augustine provides a second independently sourced pair of axes, equal self-excuse and a difference of ambition. Neither equality nor inequality on one of them orders all aspects. -/
theorem a_comparison_by_assigned_role_leaves_open_a_different_comparison_by_the_ambition_or_excuse
    {P R : Type}
    (adam eve : P)
    (excuse ambition : R)
    (degree : P → R → Nat)
    (equalExcuse : degree adam excuse = degree eve excuse)
    (unequalAim : degree adam ambition < degree eve ambition) :
    excuse ≠ ambition ∧ ¬ (∀ r, degree adam r = degree eve r) := Lombard.equal_pride_in_excusing_does_not_equate_every_aspect_of_the_fault adam eve excuse ambition degree equalExcuse unequalAim

/-- II-II.163.4, ad 3. Aquinas calls the fault venial here in the sense of easily remissible in Adam’s estimation. Lombard distinguishes the object of this error from the promise believed by Eve. The reply adds that contempt of divine justice is absent and is required for the presumption under discussion. -/
theorem mistaking_the_fault_for_easily_pardoned_differs_from_believing_the_promise_and_from_contempt_for_justice
    {P C : Type}
    (adam eve : P)
    (promise leniency : C)
    (believes : P → C → Prop)
    (despisesJustice presumptuousAgainstSpirit : P → Prop)
    (herBelief : believes eve promise)
    (hisRejection : ¬ believes adam promise)
    (hisExpectation : believes adam leniency)
    (distinguishes : ¬ despisesJustice adam)
    (properSense : ∀ p, presumptuousAgainstSpirit p → despisesJustice p) :
    (promise ≠ leniency ∧ ¬ (∀ c, believes eve c → believes adam c)) ∧ ¬ presumptuousAgainstSpirit adam := ⟨Lombard.belief_in_leniency_and_belief_in_the_serpents_promise_are_distinct_errors adam eve promise leniency believes herBelief hisRejection hisExpectation,fun h => distinguishes (properSense adam h)⟩

end Aquinas.TheFirstFallTwoKindsOfGravityAndTheTwoObjectsOfDeceptionDisputed
