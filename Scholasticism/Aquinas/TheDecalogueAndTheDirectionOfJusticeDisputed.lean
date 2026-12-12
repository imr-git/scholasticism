import Scholasticism.Aquinas.PatientEnduranceAndCareForTomorrowDisputed
import Scholasticism.Aquinas.PrudencePrecepts

namespace Aquinas.TheDecalogueAndTheDirectionOfJusticeDisputed

/-- II-II.56.1, arg. 1. The objector reasons from the Decalogue’s priority and prudence’s directive dignity by a proposed correspondence of ranks. -/
theorem the_objection_from_rank_assumes_the_primary_precepts_name_the_highest_directing_virtue_as_their_special_subject
    {V : Type}
    (principalVirtue directlyNamed : V → Prop)
    (prudence : V)
    (rank : principalVirtue prudence)
    (correspondence : ∀ v, principalVirtue v → directlyNamed v) :
    directlyNamed prudence := correspondence prudence rank

/-- II-II.56.1, arg. 2. Matthew 10 gives an instruction about prudence. That the Gospel contains the Decalogue would not alone give the reverse containment which the inference needs. -/
theorem the_gospel_command_to_be_prudent_entails_a_distinct_decalogue_entry_only_under_a_converse_inclusion
    {P : Type}
    (gospel decalogue : P → Prop)
    (prudentAsSerpents : P)
    (matthew : gospel prudentAsSerpents)
    (converse : ∀ p, gospel p → decalogue p) :
    decalogue prudentAsSerpents := converse prudentAsSerpents matthew

/-- II-II.56.1, arg. 3. Malachi is cited for the Mosaic law and Proverbs for instructions on prudent action. The objector treats ordering to the law as identity of textual membership. -/
theorem the_objection_from_proverbs_assumes_an_instruction_ordered_to_the_decalogue_must_itself_be_one_of_its_precepts
    {P : Type}
    (orderedToDecalogue statedInDecalogue : P → Prop)
    (proverbialInstruction : P)
    (relation : orderedToDecalogue proverbialInstruction)
    (transfer : ∀ p, orderedToDecalogue p → statedInDecalogue p) :
    statedInDecalogue proverbialInstruction := transfer proverbialInstruction relation

inductive LawSubject where
  | namedCommand (command : Aquinas.MoralDecalogue.Command)
  | prudenceAsDirectSubject

def inTables : LawSubject → Prop
  | .namedCommand c => c ∈ Aquinas.MoralDecalogue.firstTable ++ Aquinas.MoralDecalogue.secondTable
  | .prudenceAsDirectSubject => False

/-- II-II.56.1, s. c. Enumerating the received headings is distinct from asking which virtue directs their observance. -/
theorem the_ten_named_decalogue_subjects_leave_no_separate_entry_directly_naming_prudence :
    (∀ c, inTables (.namedCommand c)) ∧ ¬ inTables .prudenceAsDirectSubject := by
  exact ⟨Aquinas.MoralDecalogue.augustinian_numbering_covers_ten.2.2, fun h => h⟩

/-- II-II.56.1, ad 1. The reply ranks prudence by direction and justice by the debt constitutive of a precept, giving two distinct comparisons. -/
theorem priority_in_directing_virtue_need_not_be_priority_in_expressing_a_debt_which_a_precept_makes_explicit
    {V : Type}
    (higherInDirection moreDirectlyConcernsDebt : V → V → Prop)
    (prudence justice : V)
    (priority : higherInDirection prudence justice)
    (duty : moreDirectlyConcernsDebt justice prudence)
    (asymmetry : ∀ x y, moreDirectlyConcernsDebt x y → ¬ moreDirectlyConcernsDebt y x) :
    higherInDirection prudence justice ∧ ¬ moreDirectlyConcernsDebt prudence justice := ⟨priority, asymmetry justice prudence duty⟩

/-- II-II.56.1, ad 2. Aquinas describes Gospel instruction as concerning the perfection of a life. Its range includes practical means as well as ends. -/
theorem gospel_instruction_can_explicitly_reach_means_as_well_as_ends_without_requiring_the_same_narrower_list_of_subjects
    {P : Type}
    (teachesEnds teachesMeans gospel : P → Prop)
    (instruction : P)
    (meansInstruction : teachesMeans instruction ∧ ¬ teachesEnds instruction)
    (scope : ∀ p, teachesMeans p → gospel p) :
    gospel instruction ∧ ¬ teachesEnds instruction := ⟨scope instruction meansInstruction.1, meansInstruction.2⟩

/-- II-II.56.1, ad 3. The reply treats later instruction as serving Decalogue ends. The two-step result on Decalogue reasoning relates a principle and a further determination through a command. -/
theorem further_old_testament_directions_may_be_ordered_to_a_decalogue_end_through_an_intermediate_practical_consequence
    {P : Type}
    (entails : P → P → Prop)
    (principle command practicalConsequence : P)
    (proximate : entails principle command)
    (further : entails command practicalConsequence)
    (composition : ∀ x y z, entails x y → entails y z → entails x z) :
    entails principle practicalConsequence := Aquinas.MoralDecalogue.the_decalogue_mediates_two_orders_of_inference entails principle command practicalConsequence proximate further composition

/-- II-II.56.2, arg. 1. The objector compares Leviticus and Deuteronomy on injustice with the absence of parallel prohibitions for every direct fault against prudence. -/
theorem the_comparison_of_false_weights_with_direct_imprudence_assumes_equal_explicit_treatment_for_every_opposition_to_prudence
    {V : Type}
    (opposedToPrudence expresslyProhibited : V → Prop)
    (fraud rashness : V)
    (verses : expresslyProhibited fraud)
    (opposition : opposedToPrudence fraud ∧ opposedToPrudence rashness)
    (parity : ∀ x y, opposedToPrudence x → opposedToPrudence y → expresslyProhibited x → expresslyProhibited y) :
    expresslyProhibited rashness := parity fraud rashness opposition.1 opposition.2 verses

/-- II-II.56.2, arg. 2. The objector notes fraud outside sale and assumes an exclusive commercial scope for the legal prohibition. -/
theorem a_separate_commercial_prohibition_is_exhaustive_only_if_every_other_kind_of_fraud_is_excluded_from_the_general_prohibition
    {A : Type}
    (fraud commercial prohibited : A → Prop)
    (noncommercialCase : A)
    (caseGiven : fraud noncommercialCase ∧ ¬ commercial noncommercialCase)
    (restriction : ∀ a, prohibited a → commercial a) :
    ∃ a, fraud a ∧ ¬ prohibited a := ⟨noncommercialCase, caseGiven.1, fun h => caseGiven.2 (restriction noncommercialCase h)⟩

/-- II-II.56.2, arg. 3. The argument moves from the absence of a named prudence precept to an exclusion of legal prohibitions of opposed vices. -/
theorem the_objection_assumes_an_explicit_prohibition_of_a_vice_requires_an_explicit_precept_naming_its_opposed_virtue
    {V : Type}
    (prohibition preceptOfOpposite : V → Prop)
    (cunning : V)
    (absence : ¬ preceptOfOpposite cunning)
    (symmetry : ∀ v, prohibition v → preceptOfOpposite v) :
    ¬ prohibition cunning := fun h => absence (symmetry cunning h)

/-- II-II.56.2, s. c.. The contrary refers back to the two legal passages cited above. The difference of their respective subject matters yields two examples within the prohibitory law. -/
theorem the_laws_cited_against_false_accusation_and_false_weights_provide_distinct_examples_of_express_prohibition
    {A : Type}
    (expresslyForbidden : A → Prop)
    (falseAccusation falseWeights : A)
    (leviticus : expresslyForbidden falseAccusation)
    (deuteronomy : expresslyForbidden falseWeights)
    (subjects : falseAccusation ≠ falseWeights) :
    ∃ a b, a ≠ b ∧ expresslyForbidden a ∧ expresslyForbidden b := ⟨falseAccusation, falseWeights, subjects, leviticus, deuteronomy⟩

/-- II-II.56.2, ad 1. The reply recalls that the executed fraud falls under justice. The main argument proves the legal reach under this specific description. -/
theorem a_prohibition_on_injury_to_another_can_reach_the_executed_injustice_without_naming_every_prior_fault_of_practical_deliberation
    {A : Type}
    (violatesDue prohibited executedFraud : A → Prop)
    (act : A)
    (conduct : executedFraud act)
    (injury : ∀ a, executedFraud a → violatesDue a)
    (law : ∀ a, violatesDue a → prohibited a) :
    prohibited act := Aquinas.PrudencePrecepts.the_injustice_of_deception_can_be_prohibited_in_its_execution violatesDue prohibited executedFraud act conduct injury law

/-- II-II.56.2, ad 2. Aquinas reads Leviticus’s prohibition broadly and treats a commercial precept as a specific application. Its specificity does not exclude a further noncommercial case. -/
theorem one_commercially_specific_prohibition_can_coexist_with_a_general_rule_covering_noncommercial_injustice
    {A : Type}
    (unjust commercial forbidden : A → Prop)
    (exchange other : A)
    (cases : unjust exchange ∧ commercial exchange ∧ unjust other ∧ ¬ commercial other)
    (generalRule : ∀ a, unjust a → forbidden a) :
    (∃ a, commercial a ∧ forbidden a) ∧ (∃ a, ¬ commercial a ∧ forbidden a) := ⟨⟨exchange, cases.2.1, generalRule exchange cases.1⟩, ⟨other, cases.2.2.2, generalRule other cases.2.2.1⟩⟩

/-- II-II.56.2, ad 3. The reply attributes acts commanded by justice to prudence in execution. The earlier distinction between the heading of a command and what its application requires gives this compatibility. -/
theorem the_prudent_direction_of_an_act_commanded_by_justice_is_compatible_with_no_separate_prudence_heading
    {C : Type}
    (statedInDecalogue directsPrudence needsPrudence : C → Prop)
    (command : C)
    (law : statedInDecalogue command)
    (application : ∀ c, statedInDecalogue c → needsPrudence c)
    (otherMatter : ¬ directsPrudence command) :
    needsPrudence command ∧ ¬ directsPrudence command := Aquinas.PrudencePrecepts.general_commands_can_depend_on_prudence_in_their_application statedInDecalogue directsPrudence needsPrudence command law application otherMatter

end Aquinas.TheDecalogueAndTheDirectionOfJusticeDisputed
