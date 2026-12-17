import Scholasticism.Aquinas.WhatADeedProfessesAndWhatAPenaltyShowsDisputed
import Scholasticism.Aquinas.PerjuryAndTruth

namespace Aquinas.WhatIsSwornAndWhatTheSpeakerBelievesDisputed

/-- II-II.98.1, arg. 1. The two truthful failure cases are projections of the earlier calculation. -/
theorem jeremiahs_three_distinct_failures_of_an_oath_do_not_all_involve_a_materially_false_statement :
    Aquinas.GivenTestimonyAndTheConditionsOfSwearingDisputed.fitsJeremiahsRule true false true = false ∧
      Aquinas.GivenTestimonyAndTheConditionsOfSwearingDisputed.fitsJeremiahsRule true true false = false :=
  Aquinas.GivenTestimonyAndTheConditionsOfSwearingDisputed.jeremiahs_three_conditions_have_distinct_failures_of_truth_judgment_and_justice.2.2

/-- II-II.98.1, arg. 2. The objection models the invoked witness on a syllogistic principle. To make a defect about that witness the principal fault in the oath would require this ranking to govern the moral kind as well. -/
theorem the_syllogistic_analogy_ranks_the_confirming_principle_above_the_thing_confirmed
    {F : Type}
    (priorAsPrinciple priorInMoralDescription : F → F → Prop)
    (witness assertion : F)
    (syllogism : priorAsPrinciple witness assertion)
    (transfer : ∀ a b, priorAsPrinciple a b → priorInMoralDescription a b) :
    priorInMoralDescription witness assertion := transfer witness assertion syllogism

/-- II-II.98.1, arg. 3. The third case attributed to Augustine makes objective truth and a false profession of intent diverge. The fact happens to be true, although the swearer thinks otherwise. -/
theorem an_assertion_can_be_true_when_the_person_swearing_believes_it_false
    {S : Type}
    (factuallyTrue speakerBelievesTrue : S → Prop)
    (accidentalTruth : S)
    (fact : factuallyTrue accidentalTruth)
    (belief : ¬ speakerBelievesTrue accidentalTruth) :
    ¬ (∀ s, factuallyTrue s → speakerBelievesTrue s) := fun h => belief (h accidentalTruth fact)

/-- II-II.98.1, s. c.. The contrary gives a conjunction in the definition. A lie asserted without an oath is therefore outside this particular species, however wrong it may be in another respect. -/
theorem the_definition_of_perjury_as_a_sworn_lie_requires_both_the_assertion_and_the_oath
    {A : Type}
    (lie sworn perjury : A → Prop)
    (unswornAssertion : A)
    (falsehood : lie unswornAssertion)
    (noOath : ¬ sworn unswornAssertion)
    (definitionOfKind : ∀ a, perjury a → lie a ∧ sworn a) :
    lie unswornAssertion ∧ ¬ perjury unswornAssertion := ⟨falsehood, fun h => noOath (definitionOfKind unswornAssertion h).2⟩

/-- II-II.98.1, ad 1. Aquinas orders the three deficiencies. False matter directly frustrates truth, while indiscretion exposes the swearer to the danger of falsehood. Exposure to that danger need not be its realization. -/
theorem the_danger_of_swearing_indiscreetly_differs_from_uttering_a_falsehood_on_this_occasion
    {A : Type}
    (indiscreet atRiskOfFalsehood materiallyFalse : A → Prop)
    (carelessTrueOath : A)
    (careless : indiscreet carelessTrueOath)
    (danger : ∀ a, indiscreet a → atRiskOfFalsehood a)
    (happensTrue : ¬ materiallyFalse carelessTrueOath) :
    atRiskOfFalsehood carelessTrueOath ∧ ¬ materiallyFalse carelessTrueOath := ⟨danger carelessTrueOath careless, happensTrue⟩

/-- II-II.98.1, ad 2. The reply distinguishes the priority of principles in syllogism from that of an end in moral action. Swearing a truth by what Aquinas regards as a false god exhibits a fault that is not a false assertion. -/
theorem invoking_an_undue_witness_and_defeating_the_end_of_confirmation_are_different_defects
    {A : Type}
    (invokesUndueWitness assertsFalsehood : A → Prop)
    (caseInReply : A)
    (witness : invokesUndueWitness caseInReply)
    (truth : ¬ assertsFalsehood caseInReply) :
    ¬ (∀ a, invokesUndueWitness a → assertsFalsehood a) := fun h => truth (h caseInReply witness)

/-- The coordinates record objective falsity and the speaker's belief in the falsity of what is affirmed. -/
def falsityOfAffirmativeOath (factuallyTrue believedTrue : Bool) : Bool × Bool :=
  (!factuallyTrue, !believedTrue)

/-- II-II.98.1, ad 3. Augustine's three cases as read by Aquinas. -/
theorem augustines_three_oaths_have_different_material_and_formal_falsity_profiles :
    falsityOfAffirmativeOath false true = (true, false) ∧
      falsityOfAffirmativeOath false false = (true, true) ∧
      falsityOfAffirmativeOath true false = (false, true) := by decide

/-- II-II.98.2, arg. 1. The objection poses a conflict between committing a wrongful act and breaking an oath thought to require it. Aquinas’s earlier ruling excludes an obligation to perform unjust matter. -/
theorem the_apparent_dilemma_of_a_wrongful_oath_requires_both_performance_and_nonperformance_to_be_wrong
    {A : Type}
    (bindsToPerform withinPower justContent : A → Prop)
    (wrongfulAct : A)
    (judgment : ∀ a, bindsToPerform a → withinPower a)
    (justice : ∀ a, bindsToPerform a → justContent a)
    (wrongful : ¬ justContent wrongfulAct) :
    ¬ bindsToPerform wrongfulAct := Aquinas.OathsAndTestimony.a_promissory_oath_concerns_what_the_speaker_can_rightly_perform bindsToPerform withinPower justContent wrongfulAct judgment justice (Or.inr wrongful)

/-- II-II.98.2, arg. 2. The objection cites the religious life and acts of virtue. It would call the better choice perjury only on the premise that the undertaking validly excluded that choice. -/
theorem choosing_a_better_good_need_not_be_a_wrong_merely_because_the_speaker_had_sworn_to_omit_it
    {A : Type}
    (betterChoice forbiddenByValidOath : A → Prop)
    (actOfCharity : A)
    (better : betterChoice actOfCharity)
    (unbound : ¬ forbiddenByValidOath actOfCharity) :
    ∃ a, betterChoice a ∧ ¬ forbiddenByValidOath a := ⟨actOfCharity, better, unbound⟩

/-- II-II.98.2, arg. 3. The objector considers an open-ended promise to do another’s will. A later unreasonable demand refutes a universal duty only if the general promise is taken to cover that demand. -/
theorem the_unduly_burdensome_command_tests_the_scope_of_a_general_promise_of_obedience
    {A : Type}
    (requested moderate bindsUnderPromise : A → Prop)
    (demand : A)
    (requestedAct : requested demand)
    (unreasonable : ¬ moderate demand)
    (scope : ∀ a, bindsUnderPromise a → moderate a) :
    ¬ (∀ a, requested a → bindsUnderPromise a) := fun h => unreasonable (scope demand (h demand requestedAct))

/-- II-II.98.2, arg. 4. The objection cites later members joining a city and later statutes enacted by a college. The first changes the people in view, while the second can change the content in view. -/
theorem a_new_citizen_and_a_new_statute_raise_distinct_questions_of_whom_and_what_an_earlier_oath_covers
    {P R : Type}
    (originalSwearer : P → Prop)
    (originallyIncluded : R → Prop)
    (newCitizen : P)
    (newStatute : R)
    (citizenChange : ¬ originalSwearer newCitizen)
    (contentChange : ¬ originallyIncluded newStatute) :
    ¬ ((∀ p, originalSwearer p) ∨ (∀ r, originallyIncluded r)) := fun h => h.elim (fun all => citizenChange (all newCitizen)) (fun all => contentChange (all newStatute))

/-- II-II.98.2, s. c.. Aquinas cites Augustine’s condemnation of perjury. Its scope supplies a normative judgment of an actual instance without settling which omissions of a promise count as instances. -/
theorem augustines_rejection_of_perjury_in_human_affairs_concerns_actual_instances_of_the_fault
    {A : Type}
    (actualPerjury toBeRejected : A → Prop)
    (falseAttestation : A)
    (instanceOfFault : actualPerjury falseAttestation)
    (augustine : ∀ a, actualPerjury a → toBeRejected a) :
    toBeRejected falseAttestation := augustine falseAttestation instanceOfFault

/-- II-II.98.2, ad 1. The reply locates the defect in swearing what should never have been undertaken. Declining the act later does not break a valid requirement of justice. -/
theorem defective_swearing_and_refusal_to_carry_out_wrongful_matter_are_different_acts
    {A : Type}
    (defectiveSwearing breachesValidDuty : A → Prop)
    (originalOath laterRefusal : A)
    (fault : defectiveSwearing originalOath)
    (validScope : ¬ breachesValidDuty laterRefusal) :
    defectiveSwearing originalOath ∧ ¬ breachesValidDuty laterRefusal := ⟨fault, validScope⟩

/-- II-II.98.2, ad 2. Aquinas rejects the prior indiscreet undertaking as a reason to avoid the better action. A breach of obligation requires an act to lie within the valid prohibition’s scope. -/
theorem swearing_not_to_give_alms_does_not_make_the_later_act_of_almsgiving_a_breach_of_a_valid_prohibition
    {A : Type}
    (validlyProhibited breach : A → Prop)
    (alms : A)
    (betterGood : ¬ validlyProhibited alms)
    (scope : ∀ a, breach a → validlyProhibited a) :
    ¬ breach alms := fun h => betterGood (scope alms h)

/-- II-II.98.2, ad 3. The reply supplies implicit conditions. Lack of either lawfulness or bearability excludes a putative command from the duty claimed under the promise. -/
theorem a_promise_to_do_anothers_will_is_limited_by_lawfulness_and_moderation
    {A : Type}
    (lawful bearable binds : A → Prop)
    (command : A)
    (conditions : ∀ a, binds a → lawful a ∧ bearable a)
    (defect : ¬ lawful command ∨ ¬ bearable command) :
    ¬ binds command := fun h => defect.elim (fun n => n (conditions command h).1) (fun n => n (conditions command h).2)

/-- II-II.98.2, ad 4. Aquinas distinguishes membership and the force of statutes from the title provided by personal swearing. A person can share a public burden under one title while lacking the other. -/
theorem the_new_citizens_civic_duty_and_the_canons_statutory_duty_do_not_depend_on_an_earlier_personal_oath
    {P R : Type}
    (civicDuty personallySwore : P → Prop)
    (statuteBinding coveredByOath : R → Prop)
    (newcomer : P)
    (newRule : R)
    (fidelity : civicDuty newcomer)
    (afterOath : ¬ personallySwore newcomer)
    (enacted : statuteBinding newRule)
    (originalWording : ¬ coveredByOath newRule) :
    (¬ (∀ p, civicDuty p → personallySwore p)) ∧ ¬ (∀ r, statuteBinding r → coveredByOath r) := ⟨fun h => afterOath (h newcomer fidelity), fun h => originalWording (h newRule enacted)⟩

end Aquinas.WhatIsSwornAndWhatTheSpeakerBelievesDisputed
