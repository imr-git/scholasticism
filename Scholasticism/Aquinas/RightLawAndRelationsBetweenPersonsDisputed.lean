import Scholasticism.Aquinas.TheDecalogueAndTheDirectionOfJusticeDisputed
import Scholasticism.Aquinas.JusticeAndRight

namespace Aquinas.RightLawAndRelationsBetweenPersonsDisputed

/-- II-II.57.1, arg. 1. The objector reads Celsus as identifying ius with an intellectual art and applies the distinction between the art and the object of justice. -/
theorem taking_celsus_on_the_art_of_the_good_and_equitable_as_a_univocal_definition_of_ius_excludes_the_just_object
    {E : Type}
    (art objectOfJustice : E → Prop)
    (ius : E)
    (celsus : art ius)
    (distinction : ∀ x, art x → ¬ objectOfJustice x) :
    ¬ objectOfJustice ius := distinction ius celsus

/-- II-II.57.1, arg. 2. The objector takes legislative prudence as the only office of lex and transfers that exclusion across Isidore’s classification. -/
theorem the_objection_from_lex_treats_a_use_of_ius_for_legislation_as_excluding_the_sense_of_a_just_object
    {E : Type}
    (juridical objectOfJustice : E → Prop)
    (lex : E)
    (isidore : juridical lex)
    (politicalDivision : ¬ objectOfJustice lex) :
    ¬ (∀ x, juridical x → objectOfJustice x) := fun h => politicalDivision (h lex isidore)

/-- II-II.57.1, arg. 3. Augustine assigns service of God to justice. Isidore’s distinction of fas from ius is then read as excluding this case from the latter term. -/
theorem restricting_ius_to_human_matters_leaves_a_divine_service_outside_that_scope_in_the_objection
    {A : Type}
    (belongsToJustice divineService humanIus : A → Prop)
    (service : A)
    (augustine : belongsToJustice service ∧ divineService service)
    (isidoreReading : ∀ a, divineService a → ¬ humanIus a) :
    ¬ (∀ a, belongsToJustice a → humanIus a) := fun h => isidoreReading service augustine.2 (h service augustine.1)

/-- II-II.57.1, s. c.. The contrary transfers the Ethics’ identification of the just work as the object of justice through Isidore’s designation. -/
theorem isidores_gloss_of_ius_as_iustum_combines_with_aristotles_account_of_justice_producing_just_works
    {E : Type}
    (objectOfJustice : E → Prop)
    (ius justWork : E)
    (isidore : ius = justWork)
    (ethics : objectOfJustice justWork) :
    objectOfJustice ius := isidore ▸ ethics

structure JudicialVerdict where
  issuedByCourt : Bool
  amountDue : Nat
  amountAwarded : Nat

def satisfiesClaim (v : JudicialVerdict) : Prop :=
  Aquinas.JusticeAndRight.MeetsDue v.amountDue v.amountAwarded

/-- II-II.57.1, ad 1. An officially issued judgment can fail the external measure of the claim. -/
theorem juridical_office_and_the_name_of_its_verdict_do_not_guarantee_a_just_verdict :
    ∃ v, v.issuedByCourt = true ∧ ¬ satisfiesClaim v := by
  refine ⟨⟨true, 2, 1⟩, rfl, ?_⟩
  change (1 : Nat) ≠ 2
  decide

/-- II-II.57.1, ad 2. Aquinas compares the rule in the artisan’s mind to the work produced and identifies the written legal rule as an account of the just work. -/
theorem a_written_rule_can_specify_the_just_performance_without_itself_being_that_performance
    {E : Type}
    (written performed : E → Prop)
    (specifies : E → E → Prop)
    (rule work : E)
    (textual : written rule ∧ ¬ performed rule)
    (execution : performed work)
    (regulation : specifies rule work) :
    specifies rule work ∧ rule ≠ work := ⟨regulation, fun h => textual.2 (h ▸ execution)⟩

/-- II-II.57.1, ad 3. Aquinas distinguishes a human response to divine beneficence from strict equivalence of repayment. This is the ground he gives for the qualified relation to justice here. -/
theorem doing_all_within_ones_power_can_fall_short_of_equal_repayment_to_god
    {A : Type}
    (withinPower equalReturn performed : A → Prop)
    (response : A)
    (offering : withinPower response ∧ performed response)
    (disproportion : ∀ a, withinPower a → ¬ equalReturn a) :
    performed response ∧ ¬ equalReturn response := ⟨offering.2, disproportion response offering.1⟩

/-- II-II.57.2, arg. 1. The objection treats invariance in every case as necessary and states that proposed rules of human affairs admit exceptions. -/
theorem demanding_exceptionless_uniformity_as_a_condition_of_natural_right_excludes_it_when_every_candidate_has_an_exception
    {R C : Type}
    (naturalRule : R → Prop)
    (validIn : R → C → Prop)
    (invariance : ∀ r, naturalRule r → ∀ c, validIn r c)
    (exceptions : ∀ r, ∃ c, ¬ validIn r c) :
    ∀ r, ¬ naturalRule r := fun r hr => let ⟨c, hc⟩ := exceptions r; hc (invariance r hr c)

/-- II-II.57.2, arg. 2. The objection adduces the possibility of an unjust act of human will to challenge the grounding of positive right in decision. -/
theorem one_unjust_human_decision_refutes_the_unrestricted_rule_that_willing_suffices_for_justice
    {A : Type}
    (willed just : A → Prop)
    (unjustDecision : A)
    (caseGiven : willed unjustDecision ∧ ¬ just unjustDecision) :
    ¬ (∀ a, willed a → just a) := fun h => caseGiven.2 (h unjustDecision caseGiven.1)

/-- II-II.57.2, arg. 3. The objector describes divine right as exceeding nature and resting on divine authority and supposes these facts exclude both classes. -/
theorem excluding_divine_law_from_both_classes_would_refute_the_proposed_exhaustion
    {R : Type}
    (right natural positive : R → Prop)
    (divineLaw : R)
    (present : right divineLaw)
    (exclusions : ¬ natural divineLaw ∧ ¬ positive divineLaw) :
    ¬ (∀ r, right r → natural r ∨ positive r) := fun h => (h divineLaw present).elim exclusions.1 exclusions.2

/-- II-II.57.2, s. c.. Aquinas takes Aristotle’s distinction between natural and legal as a division of the politically just, with legal construed as posited. -/
theorem the_ethics_distinguishes_natural_and_legally_determined_forms_of_political_justice
    {R : Type}
    (politicallyJust natural legallyDetermined positive : R → Prop)
    (ethics : ∀ r, politicallyJust r → natural r ∨ legallyDetermined r)
    (interpretation : ∀ r, legallyDetermined r → positive r) :
    ∀ r, politicallyJust r → natural r ∨ positive r := fun r h => (ethics r h).elim Or.inl (fun hl => Or.inr (interpretation r hl))

/-- II-II.57.2, ad 1. Aquinas expressly returns to the deposit example. The theorem already applied in the question on gnome excludes the unrestricted rule in the case of a harmful return. -/
theorem an_exception_to_the_ordinary_return_of_a_deposit_can_be_judged_by_a_further_principle_of_justice
    {A : Type}
    (deposit harmfulReturn dueReturn : A → Prop)
    (exceptional : A)
    (entrusted : deposit exceptional)
    (danger : harmfulReturn exceptional)
    (judgmentRule : ∀ x, harmfulReturn x → ¬ dueReturn x) :
    ¬ (∀ x, deposit x → dueReturn x) := Aquinas.GoodCounselOrdinaryAndExceptionalJudgmentDisputed.the_deposit_example_of_natural_law_supplies_a_case_outside_unrestricted_application_of_the_ordinary_rule deposit harmfulReturn dueReturn exceptional entrusted danger judgmentRule

/-- II-II.57.2, ad 2. The reply limits positive determination to matters open to more than one choice, citing Isaiah on unjust laws. -/
theorem public_enactment_cannot_by_itself_make_a_rule_just_if_its_content_conflicts_with_natural_justice
    {R : Type}
    (enacted violatesNaturalJustice just : R → Prop)
    (rule : R)
    (enactment : enacted rule)
    (injustice : violatesNaturalJustice rule)
    (limit : ∀ r, just r → ¬ violatesNaturalJustice r) :
    enacted rule ∧ ¬ just rule := ⟨enactment, fun h => limit rule h injustice⟩

/-- II-II.57.2, ad 3. Aquinas distinguishes what is commanded because good from what is good by divine institution. The two orders of dependence can both occur among promulgated precepts. -/
theorem divine_promulgation_can_make_an_independently_good_precept_known_and_can_institute_a_further_obligation
    {R : Type}
    (promulgated antecedentlyDue dueByInstitution : R → Prop)
    (naturalPrecept institutedPrecept : R)
    (revelation : promulgated naturalPrecept ∧ antecedentlyDue naturalPrecept)
    (institution : promulgated institutedPrecept ∧ dueByInstitution institutedPrecept)
    (previouslyOpen : ¬ antecedentlyDue institutedPrecept) :
    (∃ r, promulgated r ∧ antecedentlyDue r) ∧ (∃ r, promulgated r ∧ dueByInstitution r ∧ ¬ antecedentlyDue r) := ⟨⟨naturalPrecept, revelation⟩, ⟨institutedPrecept, institution.1, institution.2, previouslyOpen⟩⟩

/-- II-II.57.3, arg. 1. The objection compares the shared practice of peoples with the proposed rule that only a natural requirement commands common agreement. -/
theorem the_jurists_account_of_a_common_usage_yields_naturality_under_the_objections_universal_agreement_rule
    {R : Type}
    (usedAcrossPeoples natural : R → Prop)
    (rule : R)
    (jurist : usedAcrossPeoples rule)
    (inference : ∀ r, usedAcrossPeoples r → natural r) :
    natural rule := inference rule jurist

/-- II-II.57.3, arg. 2. The objection appeals to Aristotle on slavery and Isidore’s listing. The formalization tests the inference from alleged overlap to identity and leaves the alleged natural origin an attributed historical premise. -/
theorem one_institution_assigned_to_both_nature_and_the_law_of_nations_does_not_establish_equality_of_the_whole_classes
    {R : Type}
    (inLawOfNations calledNatural : R → Prop)
    (citedInstitution otherRule : R)
    (claimedOverlap : inLawOfNations citedInstitution ∧ calledNatural citedInstitution)
    (possibleDifference : inLawOfNations otherRule ∧ ¬ calledNatural otherRule) :
    (∃ r, inLawOfNations r ∧ calledNatural r) ∧ ¬ (∀ r, inLawOfNations r ↔ calledNatural r) := ⟨⟨citedInstitution, claimedOverlap⟩, fun h => possibleDifference.2 ((h otherRule).1 possibleDifference.1)⟩

/-- II-II.57.3, arg. 3. The objection invokes the twofold division and rejects a single agreement among all peoples as a source of their common law. -/
theorem the_objection_from_no_universal_compact_depends_on_all_positive_right_requiring_one_such_compact
    {R : Type}
    (natural positive universalCompact : R → Prop)
    (commonRule : R)
    (division : natural commonRule ∨ positive commonRule)
    (noCompact : ¬ universalCompact commonRule)
    (proposedRequirement : ∀ r, positive r → universalCompact r) :
    natural commonRule := division.elim id (fun h => False.elim (noCompact (proposedRequirement commonRule h)))

/-- II-II.57.3, s. c.. The contrary cites Isidore’s threefold list. The different positions assigned to natural right and the law of nations distinguish those entries in that list. -/
theorem isidores_three_headings_leave_natural_civil_and_national_usage_distinguishable_as_terms_of_his_classification
    {H I : Type}
    (position : H → I)
    (natural nations : H)
    (listedSeparately : position natural ≠ position nations) :
    natural ≠ nations := fun h => listedSeparately (congrArg position h)

/-- II-II.57.3, ad 1. The reply directs the reader to the prior distinction. Its application to the allocation of a field separates its intrinsic features from the practical effects considered. -/
theorem a_widespread_judgment_of_natural_reason_can_concern_consequences_that_are_not_fixed_by_a_thing_in_itself
    {A : Type}
    (fitInItself fitByConsequence recognizedByReason : A → Prop)
    (fieldAllocation : A)
    (indeterminate : ¬ fitInItself fieldAllocation)
    (consequences : fitByConsequence fieldAllocation)
    (comparison : ∀ a, fitByConsequence a → recognizedByReason a) :
    recognizedByReason fieldAllocation ∧ ¬ fitInItself fieldAllocation := Aquinas.JusticeAndRight.reason_can_recognize_a_fitting_arrangement_through_its_consequences fitInItself fitByConsequence recognizedByReason fieldAllocation indeterminate consequences comparison

/-- II-II.57.3, ad 2. Aquinas denies that a particular person is intrinsically a slave to another, then appeals to an Aristotelian claim of utility. The inference isolates these descriptions, without establishing the historical claim of utility. -/
theorem an_asserted_consequence_of_a_social_arrangement_does_not_establish_an_intrinsic_assignment_of_one_person_to_another
    {R : Type}
    (allegedUtility intrinsicallyAssigned : R → Prop)
    (historicalRelation : R)
    (attributedPremise : allegedUtility historicalRelation)
    (noIntrinsicAssignment : ¬ intrinsicallyAssigned historicalRelation) :
    ¬ (∀ r, allegedUtility r → intrinsicallyAssigned r) := fun h => noIntrinsicAssignment (h historicalRelation attributedPremise)

/-- II-II.57.3, ad 3. The reply cites Gaius and explains that natural reason can establish a common usage by a proximate inference concerning equity. -/
theorem an_equity_recognized_by_natural_reason_need_not_depend_on_a_special_enactment_by_all_peoples
    {R : Type}
    (recognizedEquity needsUniversalEnactment : R → Prop)
    (commonRule : R)
    (proximateInference : recognizedEquity commonRule)
    (noSpecialAct : ¬ needsUniversalEnactment commonRule) :
    ∃ r, recognizedEquity r ∧ ¬ needsUniversalEnactment r := ⟨commonRule, proximateInference, noSpecialAct⟩

/-- II-II.57.4, arg. 1. The objection moves from Ambrose’s rule applying to all persons to an absence of relevant differences among relations. -/
theorem ambroses_general_rule_to_give_each_person_what_is_due_does_not_yield_identical_dues_without_a_uniformity_assumption
    {P D : Type}
    (whatIsDue : P → D)
    (participant : P → Prop)
    (first second : P)
    (persons : participant first ∧ participant second)
    (uniformity : ∀ x y, participant x → participant y → whatIsDue x = whatIsDue y) :
    whatIsDue first = whatIsDue second := uniformity first second persons.1 persons.2

/-- II-II.57.4, arg. 2. The objector construes the law’s relation to the common good as excluding family relationships. -/
theorem law_ordered_to_civic_good_excludes_a_household_right_only_if_the_households_concerns_cannot_fall_under_civic_good
    {R : Type}
    (civic household legallyRegulated : R → Prop)
    (relationship : R)
    (domestic : household relationship)
    (disjoint : ∀ r, household r → ¬ civic r)
    (restriction : ∀ r, legallyRegulated r → civic r) :
    ¬ legallyRegulated relationship := fun h => disjoint relationship domestic (restriction relationship h)

/-- II-II.57.4, arg. 3. The objection compares civic offices with household statuses and assumes any difference of office suffices to distinguish a kind of right in the same sense. -/
theorem analogous_differences_among_offices_would_extend_the_proposed_special_classification_if_every_difference_of_rank_were_sufficient
    {P R : Type}
    (office : P → R)
    (kindOfRight : P → R)
    (first second : P)
    (officesDiffer : office first ≠ office second)
    (proposedRule : ∀ x y, kindOfRight x = kindOfRight y → office x = office y) :
    kindOfRight first ≠ kindOfRight second := fun h => officesDiffer (proposedRule first second h)

/-- II-II.57.4, s. c.. The contrary cites Aristotle’s distinct positions for political, paternal and other domestic relations. Two different assignments already exclude identity of those relational descriptions. -/
theorem aristotles_political_and_domestic_terms_can_differ_with_the_relations_to_which_they_are_applied
    {R K : Type}
    (kindOfRight : R → K)
    (domestic civic : R)
    (division : kindOfRight domestic ≠ kindOfRight civic) :
    domestic ≠ civic := fun h => division (congrArg kindOfRight h)

/-- II-II.57.4, ad 1. The selected inference concerns Aquinas’s self-payment example. His extension of the example to historical household relations requires additional premises. -/
theorem giving_oneself_what_one_already_has_lacks_the_distinct_other_required_by_the_strict_relational_case
    {P : Type}
    (strictJustice : P → P → Prop)
    (person : P)
    (alterity : ∀ x y, strictJustice x y → x ≠ y) :
    ¬ strictJustice person person := fun h => alterity person person h rfl

/-- II-II.57.4, ad 2. The reply recognizes child and enslaved person as subsisting human beings distinct from others. It gives this as a ground for legal duties even under the historical household description. -/
theorem a_household_relation_does_not_erase_the_distinct_personhood_on_which_a_legal_duty_can_be_grounded
    {P : Type}
    (inHousehold distinctPersons lawCanAddress : P → P → Prop)
    (adult otherPerson : P)
    (relation : inHousehold adult otherPerson)
    (personhood : distinctPersons adult otherPerson)
    (legalGround : ∀ x y, distinctPersons x y → lawCanAddress x y) :
    inHousehold adult otherPerson ∧ lawCanAddress adult otherPerson := ⟨relation, legalGround adult otherPerson personhood⟩

/-- II-II.57.4, ad 3. The reply distinguishes differing duties of civic offices from the distinction of relations in the historical household analysis. -/
theorem a_difference_in_the_duties_of_two_civic_offices_is_compatible_with_both_holders_having_full_civic_right
    {P D : Type}
    (civicPerson : P → Prop)
    (officeDebt : P → D)
    (magistrate priest : P)
    (standing : civicPerson magistrate ∧ civicPerson priest)
    (offices : officeDebt magistrate ≠ officeDebt priest) :
    civicPerson magistrate ∧ civicPerson priest ∧ magistrate ≠ priest := ⟨standing.1, standing.2, fun h => offices (congrArg officeDebt h)⟩

end Aquinas.RightLawAndRelationsBetweenPersonsDisputed
