import Scholasticism.Aquinas.PreceptsOfTemperance
import Scholasticism.Aquinas.KindsAndObjectsOfSexualWrong
import Scholasticism.Lombard.OathObligationAndGraceArguments
import Scholasticism.Aquinas.TheRomanTunicTheLiturgicalVestmentAndTheWorkOfTheArtisanDisputed

namespace Aquinas.TheCommandmentAgainstCovetingAndTheOrderOfTheFirstPreceptsDisputed

/-- II-II.170.1, arg. 1. The objection compares fortitude in rank to temperance, then transfers that comparison to the Decalogue. The inference needs a rule giving the vices opposed to every higher virtue at least the direct relation to another person that belongs to adultery. These are distinct comparisons. -/
theorem the_order_of_virtues_does_not_by_itself_order_the_wrong_directly_named_in_each_commandment
    {V : Type}
    (outranks : V → V → Prop)
    (directlyNamed : V → Prop)
    (fortitude temperance : V)
    (priority : outranks fortitude temperance)
    (text : directlyNamed temperance)
    (distinction : ¬ directlyNamed fortitude) :
    ¬ (∀ x y, outranks x y → directlyNamed y → directlyNamed x) := fun h => distinction (h _ _ priority text)

/-- II-II.170.1, arg. 2. The objection places gluttony and other sexual wrongs under temperance. The treatment of adultery in q.154 contributes the additional relation to an existing marriage. This distinguishes a named ground from the shared classification of the acts. -/
theorem membership_in_the_same_field_of_temperance_does_not_supply_adulterys_additional_marital_wrong
    {A : Type}
    (adulterous intrudes hasMaritalWrong relatedToTemperance : A → Prop)
    (act meal : A)
    (caseGiven : adulterous act)
    (marriage : ∀ a, adulterous a → intrudes a)
    (right : ∀ a, intrudes a → hasMaritalWrong a)
    (scope : relatedToTemperance meal ∧ ¬ hasMaritalWrong meal) :
    hasMaritalWrong act ∧ ¬ (∀ a, relatedToTemperance a → hasMaritalWrong a) := ⟨Aquinas.KindsAndObjectsOfSexualWrong.adultery_includes_the_violation_of_an_existing_marital_bond adulterous intrudes hasMaritalWrong act caseGiven marriage right,fun h => scope.2 (h _ scope.1)⟩

/-- II-II.170.1, arg. 3. The lawgiver aims at virtue, and removes obstacles by prohibition. Turning that purpose into a claim about the form of an individual precept requires an extra premise. The earlier analysis of the universal educational end of the law isolates this transfer. -/
theorem a_legislators_positive_end_gives_a_positive_form_to_each_first_precept_only_under_a_transfer_rule
    {C : Type}
    (firstPrecept aimsAtVirtue positiveForm : C → Prop)
    (command : C)
    (first : firstPrecept command)
    (purpose : ∀ c, firstPrecept c → aimsAtVirtue c)
    (disputed : ∀ c, aimsAtVirtue c → positiveForm c) :
    positiveForm command := Aquinas.TheDebtsOfTheDecalogueAndTheOrderOfTheFirstTableDisputed.the_universal_scope_of_the_laws_educational_end_need_not_be_the_immediate_scope_of_every_first_precept firstPrecept aimsAtVirtue positiveForm command first purpose disputed

/-- II-II.170.1, s. c.. The contrary appeals to Scripture. The body distinguishes the deed and the desire in Exodus 20. Lombard III.40 c.1 explains the independent scope of the prohibitions in precisely these terms. Apply his internal witness and join it to a case of the external prohibition. -/
theorem the_command_against_coveting_reaches_a_desire_before_it_issues_in_an_external_violation_of_a_marital_bond
    {C : Type}
    (covets acts forbiddenDesire forbiddenDeed : C → Prop)
    (desire deed : C)
    (intention : covets desire)
    (unperformed : ¬ acts desire)
    (ninth : ∀ x, covets x → forbiddenDesire x)
    (action : acts deed)
    (sixth : ∀ x, acts x → forbiddenDeed x) :
    forbiddenDesire desire ∧ ¬ (∀ x, forbiddenDesire x → acts x) ∧ forbiddenDeed deed ∧ desire ≠ deed := by
  have inner := Lombard.prohibiting_an_internal_desire_reaches_a_case_without_the_corresponding_external_act desire covets acts forbiddenDesire intention unperformed ninth
  exact ⟨inner.1,inner.2,sixth _ action,fun h => unperformed (h ▸ action)⟩

/-- II-II.170.1, ad 1. The reply invokes Sirach and distinguishes species of faults from their possible consequences. The Decalogue can reach a consequence sometimes traceable to daring even if the interior movement is not the act directly named. -/
theorem a_reckless_disposition_can_fall_under_the_decalogue_indirectly_through_a_prohibited_effect
    {V E : Type}
    (leadsTo : V → E → Prop)
    (prohibited : E → Prop)
    (indirectlyCovered : V → Prop)
    (daring : V)
    (offense : E)
    (caseGiven : leadsTo daring offense)
    (command : prohibited offense)
    (relation : ∀ v e, leadsTo v e → prohibited e → indirectlyCovered v) :
    indirectlyCovered daring := Aquinas.PreceptsOfTemperance.a_precept_about_an_effect_can_indirectly_concern_an_inner_vice leadsTo prohibited indirectlyCovered daring offense caseGiven command relation

/-- II-II.170.1, ad 2. Aquinas treats adultery as violating an existing marital obligation. His comparison with other lusts assumes his historical account of marital authority and his reading of First Corinthians. The deduction isolates the injury to a neighbor as the ground relevant to the commandment. -/
theorem the_relational_wrong_to_the_spouse_of_an_existing_marriage_enters_the_argument_about_charity
    {A : Type}
    (violatesMarriage injuresNeighbor concernsCharity : A → Prop)
    (offense : A)
    (bond : violatesMarriage offense)
    (injury : ∀ a, violatesMarriage a → injuresNeighbor a)
    (love : ∀ a, injuresNeighbor a → concernsCharity a) :
    concernsCharity offense := Aquinas.PreceptsOfTemperance.an_offense_against_a_marital_bond_has_a_direct_relation_to_neighbor_love violatesMarriage injuresNeighbor concernsCharity offense bond injury love

/-- II-II.170.1, ad 3. Aquinas reads the Decalogue as common principles and appeals to Augustine on the variability of positive observance. The preceding study of Roman conventions exhibits the relevant change in the order of quantifiers. It illustrates this inference without making the tunic example exhaustive of temperance. -/
theorem common_principles_can_direct_temperance_without_prescribing_one_identical_positive_observance_for_all_customs
    : (∀ period, ∃ choice, Aquinas.TheRomanTunicTheLiturgicalVestmentAndTheWorkOfTheArtisanDisputed.fitsReportedCustom period choice) ∧
      (∀ choice, ¬ (∀ period, Aquinas.TheRomanTunicTheLiturgicalVestmentAndTheWorkOfTheArtisanDisputed.fitsReportedCustom period choice)) :=
  Aquinas.TheRomanTunicTheLiturgicalVestmentAndTheWorkOfTheArtisanDisputed.a_common_rational_capacity_to_select_fitting_dress_does_not_require_one_garment_to_fit_all_times

/-- II-II.170.2, arg. 1. The objector cites Sirach on pride as the beginning of sin. A causal beginning can remain hard to recognize and thus lack the status Aquinas gives to first principles of law. The shift in the sense of being first is decisive. -/
theorem a_hidden_principle_of_sins_and_a_self_evident_principle_of_law_have_different_criteria_of_priority
    {P : Type}
    (causesSins evident firstLaw : P → Prop)
    (pride : P)
    (origin : causesSins pride)
    (hidden : ¬ evident pride)
    (initial : ∀ p, firstLaw p → evident p) :
    causesSins pride ∧ ¬ firstLaw pride := ⟨origin,fun h => hidden (initial _ h)⟩

/-- II-II.170.2, arg. 2. The objection cites humility’s disposition to obedience and meekness in accepting Scripture. The previous account of humility separates disposition to a good order from directly attaining the object upon which priority depends. -/
theorem the_disposition_by_which_humility_prepares_for_obedience_does_not_establish_its_own_priority_as_a_first_precept
    {V : Type}
    (disposes reachesObject ranksFirst : V → Prop)
    (humility : V)
    (preparation : disposes humility)
    (indirect : ¬ reachesObject humility)
    (priority : ∀ v, ranksFirst v → reachesObject v) :
    ∃ v, disposes v ∧ ¬ ranksFirst v := Aquinas.HumilityAndAspiration.disposing_the_appetite_to_right_order_and_having_the_last_end_as_object_differ disposes reachesObject ranksFirst humility preparation indirect priority

/-- II-II.170.2, arg. 3. Augustine’s Rule asks those living together to respect the onlooker. Aquinas has already shown that a gesture can be pertinent to affability by its effect on company and to truthfulness by signification. The reply adds a distinction from injury belonging to the kind of act itself. -/
theorem the_relevance_of_a_gesture_to_affability_is_insufficient_to_establish_that_its_kind_directly_injures_a_neighbor
    {A : Type}
    (manifests affects truthConcern sociableConcern directInjury : A → Prop)
    (bearing : A)
    (expression : manifests bearing)
    (neighbor : affects bearing)
    (truthRule : ∀ a, manifests a → truthConcern a)
    (company : ∀ a, affects a → sociableConcern a)
    (signOnly : ¬ directInjury bearing) :
    (∃ a, truthConcern a ∧ sociableConcern a) ∧ ¬ (∀ a, affects a → directInjury a) := ⟨Aquinas.TheSignsOfCharacterTheMeasureOfPlayAndThePerformersNeedDisputed.one_gesture_can_come_under_truthfulness_as_a_sign_and_affability_in_its_effect_on_neighbors manifests affects truthConcern sociableConcern bearing expression neighbor truthRule company,fun h => signOnly (h _ neighbor)⟩

/-- II-II.170.2, s. c.. The contrary leaves the Scripture reference unstated. The body identifies the command concerning parental honor among the commandments that can reach effects of interior faults. The argument is conditional on the specified connection of fault and effect. -/
theorem the_authority_of_the_command_to_honor_parents_reaches_a_possible_effect_of_pride_or_anger
    {V E : Type}
    (leadsTo : V → E → Prop)
    (prohibited : E → Prop)
    (indirectlyCovered : V → Prop)
    (pride : V)
    (dishonor : E)
    (caseGiven : leadsTo pride dishonor)
    (command : prohibited dishonor)
    (relation : ∀ v e, leadsTo v e → prohibited e → indirectlyCovered v) :
    indirectlyCovered pride := Aquinas.PreceptsOfTemperance.a_precept_about_an_effect_can_indirectly_concern_an_inner_vice leadsTo prohibited indirectlyCovered pride dishonor caseGiven command relation

/-- II-II.170.2, ad 1. The reply grants priority to pride among faults while pointing to its concealment in the heart. First principles of the Decalogue are evident in themselves. The two kinds of priority therefore need not have the same extension. -/
theorem a_fault_can_have_causal_priority_without_being_an_obvious_principle_for_every_hearer
    {P : Type}
    (causesSins evident firstLaw : P → Prop)
    (pride : P)
    (origin : causesSins pride)
    (hidden : ¬ evident pride)
    (criterion : ∀ p, firstLaw p → evident p) :
    causesSins pride ∧ ¬ firstLaw pride := a_hidden_principle_of_sins_and_a_self_evident_principle_of_law_have_different_criteria_of_priority causesSins evident firstLaw pride origin hidden criterion

/-- II-II.170.2, ad 2. Aquinas answers that prescriptions which induce observance of a law presuppose a law already given. Where a command of humility or meekness has this function it has an antecedent in the order of exposition and cannot be first in that order. -/
theorem an_instruction_to_observe_a_law_presupposes_an_identifiable_law_to_observe
    {C : Type}
    (presupposes : C → C → Prop)
    (foundational : C → Prop)
    (observance law : C)
    (antecedent : presupposes observance law)
    (first : ∀ c, foundational c → ∀ l, ¬ presupposes c l) :
    ¬ foundational observance ∧ ¬ (∀ c, foundational c) := by
  have later : ¬ foundational observance := fun h => first _ h _ antecedent
  exact ⟨later,fun h => later (h _)⟩

/-- II-II.170.2, ad 3. The reply distinguishes an offense conveyed by a gesture as a sign from the injury intrinsic to the kinds of act named in the Decalogue. The comparison depends on the ground of the offense. Identity of the person affected does not entail identity of that ground. -/
theorem the_same_neighbor_can_be_affected_by_a_sign_or_be_injured_by_the_kind_of_action_itself
    {A P : Type}
    (neighbor : A → P)
    (byItsKind : A → Prop)
    (gesture offense : A)
    (person : P)
    (observer : neighbor gesture = person ∧ neighbor offense = person)
    (expressive : ¬ byItsKind gesture)
    (intrinsic : byItsKind offense) :
    neighbor gesture = neighbor offense ∧ gesture ≠ offense := ⟨observer.1.trans observer.2.symm,fun h => expressive (h ▸ intrinsic)⟩

end Aquinas.TheCommandmentAgainstCovetingAndTheOrderOfTheFirstPreceptsDisputed
