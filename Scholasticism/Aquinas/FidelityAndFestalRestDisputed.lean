import Scholasticism.Aquinas.PeaceOfficeAndIntentionDisputed

namespace Aquinas.FidelityAndFestalRestDisputed

/-- II-II.40.3, arg. 1. The objector reads Deuteronomy 16 as a condition on how a just object is pursued. Its inference concerns the incompatibility of wrongdoing in the means with complete justice. -/
theorem deuteronomys_requirement_of_a_just_manner_rules_out_an_unjust_means_even_when_the_end_is_called_just
    {A : Type}
    (justAim unjustMeans justAct : A → Prop)
    (caseAtIssue : A)
    (aim : justAim caseAtIssue)
    (manner : unjustMeans caseAtIssue)
    (deuteronomy : ∀ a, justAct a → ¬ unjustMeans a) :
    justAim caseAtIssue ∧ ¬ justAct caseAtIssue := ⟨aim, fun h => deuteronomy caseAtIssue h manner⟩

/-- II-II.40.3, arg. 2. The objection invokes Augustine on fidelity under opposition. Aquinas’s earlier formal account of the scope of a pledge applies directly to the example. -/
theorem augustines_account_of_fidelity_includes_a_pledge_made_to_an_opponent
    {P : Type}
    (opponent promiseMade pledgeBinds : P → Prop)
    (person : P)
    (relationship : opponent person)
    (promised : promiseMade person)
    (fidelity : ∀ p, promiseMade p → pledgeBinds p) :
    ∃ p, opponent p ∧ pledgeBinds p := Aquinas.CharityAndPublicPeace.a_promise_to_an_opponent_still_binds opponent promiseMade pledgeBinds person relationship promised fidelity

/-- II-II.40.3, arg. 3. The argument from Matthew 7 treats the person opposed to us as a neighbor. The proof isolates the inclusive scope of the obligation of reciprocity. -/
theorem including_an_opponent_among_neighbors_brings_that_person_within_the_scope_of_the_golden_rule
    {P : Type}
    (opponent neighbor owedReciprocity : P → Prop)
    (neighborLove : ∀ p, opponent p → neighbor p)
    (matthew : ∀ p, neighbor p → owedReciprocity p) :
    ∀ p, opponent p → owedReciprocity p := fun p h => matthew p (neighborLove p h)

/-- II-II.40.3, s. c.. Augustine appeals to a particular narrative in Joshua against the objection’s universal reading. The proof concerns the logical role assigned to that citation. -/
theorem augustines_use_of_joshua_functions_as_a_counterinstance_to_an_unrestricted_exegetical_claim
    {E : Type}
    (fallsUnderReading contradictsNarrative : E → Prop)
    (passage : E)
    (joshua : fallsUnderReading passage)
    (augustinesJudgment : ¬ contradictsNarrative passage) :
    ¬ (∀ e, fallsUnderReading e → contradictsNarrative e) := fun h => augustinesJudgment (h passage joshua)

/-- II-II.40.3, ad arg.. The joint answer retains obligations of truth and pledged faith. The proof takes the case of a true statement accompanying a broken pledge, isolating the distinction between the two obligations. -/
theorem a_prohibition_of_false_assertion_and_breach_of_faith_does_not_collapse_those_two_faults_into_one
    {A : Type}
    (statesFalse breaksPledge faithful : A → Prop)
    (breach : A)
    (trueStatement : ¬ statesFalse breach)
    (omission : breaksPledge breach)
    (promised : ∀ a, faithful a → ¬ breaksPledge a) :
    ∃ a, ¬ statesFalse a ∧ ¬ faithful a := ⟨breach, trueStatement, fun h => promised breach h omission⟩

/-- II-II.40.4, arg. 1. The objection reads Exodus 20 on rest as an unrestricted incompatibility between the character of the day and a troublesome activity. -/
theorem the_objection_from_exodus_treats_the_rest_required_on_a_feast_as_excluding_every_disquieting_activity
    {A : Type}
    (disturbsRest possibleOnFeast : A → Prop)
    (activity : A)
    (disturbance : disturbsRest activity)
    (readingOfRest : ∀ a, possibleOnFeast a → ¬ disturbsRest a) :
    ¬ possibleOnFeast activity := fun h => readingOfRest activity h disturbance

/-- II-II.40.4, arg. 2. The objection invokes Isaiah 58 on quarrels during a fast and transfers the rebuke to the stronger case proposed for a festive day. -/
theorem the_argument_from_isaiah_requires_a_transfer_of_the_rebuke_from_a_fast_to_a_feast
    {A : Type}
    (censuredOnFast censuredOnFeast : A → Prop)
    (quarrel : A)
    (isaiah : censuredOnFast quarrel)
    (transfer : ∀ a, censuredOnFast a → censuredOnFeast a) :
    censuredOnFeast quarrel := transfer quarrel isaiah

/-- II-II.40.4, arg. 3. The objection assumes the matter is disordered in itself and invokes the principle that avoidance of temporal disadvantage cannot excuse such disorder. -/
theorem preventing_temporal_loss_cannot_justify_an_intrinsically_disordered_act_under_the_objections_premise
    {A : Type}
    (intrinsicallyDisordered preventsLoss justifiedByLoss : A → Prop)
    (caseAtIssue : A)
    (assumption : intrinsicallyDisordered caseAtIssue)
    (endSought : preventsLoss caseAtIssue)
    (principle : ∀ a, intrinsicallyDisordered a → ¬ justifiedByLoss a) :
    preventsLoss caseAtIssue ∧ ¬ justifiedByLoss caseAtIssue := ⟨endSought, principle caseAtIssue assumption⟩

/-- II-II.40.4, s. c.. The opposing citation gives Aquinas a case of conduct on the Sabbath that the source commends. At issue in the proof is the universal force of the proposed ban. -/
theorem the_citation_from_first_maccabees_has_the_logical_force_of_a_counterexample_to_an_absolute_prohibition
    {A : Type}
    (onSabbath commended forbiddenByAbsoluteRule : A → Prop)
    (exampleFromText : A)
    (maccabees : onSabbath exampleFromText ∧ commended exampleFromText)
    (censure : ∀ a, commended a → ¬ forbiddenByAbsoluteRule a) :
    ¬ (∀ a, onSabbath a → forbiddenByAbsoluteRule a) := fun h => censure exampleFromText maccabees.2 (h exampleFromText maccabees.1)

/-- II-II.40.4, ad arg.. Aquinas answers the objections by his distinction in the response, illustrated by healing in John 7. Applying the earlier necessity theorem preserves the temporal limit of that argument. -/
theorem an_exception_illustrated_by_healing_on_the_sabbath_does_not_continue_after_the_need_has_ceased
    {S : Type}
    (urgent exceptionApplies : S → Prop)
    (afterNeed : S)
    (cessation : ¬ urgent afterNeed)
    (limited : ∀ s, exceptionApplies s → urgent s) :
    ¬ exceptionApplies afterNeed := Aquinas.CharityAndPublicPeace.a_necessity_exception_ceases_when_its_condition_ceases urgent exceptionApplies afterNeed cessation limited

end Aquinas.FidelityAndFestalRestDisputed
