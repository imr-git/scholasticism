import Scholasticism.Lombard.MixedWorshipAffinityAndSponsorshipArguments
import Scholasticism.Aquinas.HistoricalGuardianshipOverlappingLegalTermsAndPersonalConsentDisputed

namespace Aquinas.TheMaritalPromiseFamilyReverenceAndTransmittedDegreesOfAffinityDisputed

/-- II-II.154.8, arg. 1. The objection moves from variation in the second person’s condition to the absence of a single kind of breach by the married person. The two varying facts have different subjects and need not covary. -/
theorem different_conditions_of_a_second_party_leave_open_a_common_breach_of_fidelity_by_the_married_party
    {A K : Type}
    (breaksFidelity : A → Prop)
    (otherCondition : A → K)
    (first second : A)
    (common : breaksFidelity first ∧ breaksFidelity second)
    (different : otherCondition first ≠ otherCondition second) :
    ¬ (∀ a b, breaksFidelity a → breaksFidelity b → otherCondition a = otherCondition b) := fun h => different (h first second common.1 common.2)

/-- II-II.154.8, arg. 2. The objection relies on a saying attributed to Sextus through Jerome. Its extended description need not entail a violation of the particular promise made to the spouse. -/
theorem the_rhetorical_use_of_adulter_for_a_spouses_excess_is_insufficient_for_the_strict_breach_of_fidelity
    {A : Type}
    (calledAdultery breachesPromise : A → Prop)
    (maritalCase : A)
    (rhetorical : calledAdultery maritalCase ∧ ¬ breachesPromise maritalCase) :
    ¬ (∀ a, calledAdultery a ↔ breachesPromise a) := Aquinas.FormsOfCivicAndHouseholdPrudenceDisputed.retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain calledAdultery breachesPromise maritalCase rhetorical

/-- II-II.154.8, arg. 3. The objection treats the husband’s and father’s relationship to a woman as the same feature of authority. Aquinas distinguishes an already existing marriage from a guardianship over arranging a future marriage. His premise concerns the institutional categories in his society. -/
theorem two_medieval_categories_involving_a_relationship_to_another_person_need_not_involve_the_same_relationship
    {A R : Type}
    (relation : A → R)
    (first second : A)
    (marriage guardianship : R)
    (firstCase : relation first = marriage)
    (secondCase : relation second = guardianship)
    (different : marriage ≠ guardianship) :
    relation first ≠ relation second := fun h => different (firstCase.symm.trans (h.trans secondCase))

/-- II-II.154.8, s. c.. The contrary quotes Leo on conduct against the marriage pact. Aquinas’s formal account locates the additional wrong in the violation of a standing bond and the fidelity owed to the spouse. -/
theorem leos_definition_treats_breach_of_the_marital_compact_as_an_additional_relational_wrong
    {A : Type}
    (adulterous breachesPact relationalWrong : A → Prop)
    (act : A)
    (leo : adulterous act)
    (bond : ∀ a, adulterous a → breachesPact a)
    (fidelity : ∀ a, breachesPact a → relationalWrong a) :
    relationalWrong act := Aquinas.KindsAndObjectsOfSexualWrong.adultery_includes_the_violation_of_an_existing_marital_bond adulterous breachesPact relationalWrong act leo bond fidelity

/-- II-II.154.8, ad 1. Aquinas distinguishes two questions about whose relation supplies the description. The occurrence of the second predicate in some cases cannot cancel the standing marital obligation of the first person. -/
theorem one_act_can_be_named_by_the_married_agents_breach_and_by_an_additional_condition_of_the_other_party
    {A : Type}
    (breaksOwnBond otherStatus : A → Prop)
    (first second : A)
    (double : breaksOwnBond first ∧ otherStatus first)
    (simple : breaksOwnBond second ∧ ¬ otherStatus second) :
    (∃ a, breaksOwnBond a ∧ otherStatus a) ∧ ¬ (∀ a, breaksOwnBond a → otherStatus a) := Aquinas.MoralGoodness.accidentally_conjoined_species_can_diverge breaksOwnBond otherStatus first second double simple

/-- II-II.154.8, ad 2. Aquinas explains the saying about excess as a qualified use of adulter. He distinguishes misuse he attributes to the case and the specific breach of fidelity that defines adultery in his ordinary sense. -/
theorem what_aquinas_considers_an_inordinate_use_within_marriage_does_not_thereby_breach_exclusivity
    {A : Type}
    (describedAsMisuse breaksFidelity : A → Prop)
    (caseInMarriage : A)
    (aquinas : describedAsMisuse caseInMarriage)
    (exclusivity : ¬ breaksFidelity caseInMarriage) :
    ¬ (∀ a, describedAsMisuse a → breaksFidelity a) := fun h => exclusivity (h caseInMarriage aquinas)

/-- II-II.154.8, ad 3. The reply draws on different relations to marriage, a present bond and an assumed power over a future arrangement. A common orientation toward marriage therefore need not imply identity of those relations. -/
theorem an_existing_marital_obligation_and_a_guardians_role_in_a_future_arrangement_are_distinct_in_aquinass_account
    {R : Type}
    (concernsMarriage alreadyMarried : R → Prop)
    (bond custody : R)
    (shared : concernsMarriage bond ∧ concernsMarriage custody)
    (form : alreadyMarried bond ∧ ¬ alreadyMarried custody) :
    concernsMarriage bond ∧ concernsMarriage custody ∧ bond ≠ custody := ⟨shared.1,shared.2,fun h => form.2 (h ▸ form.1)⟩

/-- II-II.154.9, arg. 1. The objection reasons from the word’s formation to an unrestricted equivalence with sexual wrongdoing in general. A case of a broader description outside the kinship condition suffices to refute that equivalence. -/
theorem an_etymology_from_the_privative_of_chastity_need_not_fix_the_proper_range_of_incestus
    {A : Type}
    (broadlyUnchaste violatesKinship : A → Prop)
    (other : A)
    (caseAtIssue : broadlyUnchaste other ∧ ¬ violatesKinship other) :
    ¬ (∀ a, broadlyUnchaste a ↔ violatesKinship a) := Aquinas.FormsOfCivicAndHouseholdPrudenceDisputed.retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain broadlyUnchaste violatesKinship other caseAtIssue

/-- II-II.154.9, arg. 2. The objection observes that blood kinship and affinity differ. Their difference as relations fails to entail a different moral ground where both involve an obligation of family reverence. -/
theorem distinct_relations_of_blood_and_affinity_can_supply_a_common_normative_consideration
    {R G : Type}
    (ground : R → G)
    (blood affinal : R)
    (relations : blood ≠ affinal)
    (sharedGround : ground blood = ground affinal) :
    ¬ (∀ r s, r ≠ s → ground r ≠ ground s) := fun h => h blood affinal relations sharedGround

/-- II-II.154.9, arg. 3. The objection appeals to changes in what was allowed. Aquinas distinguishes the immediate parent-child relationship from more remote degrees historically subject to varying rules. Variation within the latter group gives no conclusion about every degree. -/
theorem variation_across_periods_in_a_rule_for_one_degree_does_not_itself_establish_variation_in_every_kinship_rule
    {R : Type}
    (changesAcrossPeriods : R → Prop)
    (remote immediate : R)
    (variation : changesAcrossPeriods remote)
    (fixed : ¬ changesAcrossPeriods immediate) :
    (∃ r, changesAcrossPeriods r) ∧ ¬ (∀ r, changesAcrossPeriods r) := ⟨⟨remote,variation⟩,fun h => fixed (h immediate)⟩

/-- II-II.154.9, s. c.. Aquinas reads Leviticus 18 as expressing a special obligation of reverence within close family relationships. That prior obligation supplies one of his several grounds for the distinct category. -/
theorem a_prior_family_obligation_distinguishes_the_kinship_case_under_the_articles_measure_of_reverence
    {P : Type}
    (closeKin owesReverence standingDebt : P → Prop)
    (relative : P)
    (family : closeKin relative)
    (piety : ∀ p, closeKin p → owesReverence p)
    (obligation : ∀ p, owesReverence p → standingDebt p) :
    standingDebt relative := Aquinas.KindsAndObjectsOfSexualWrong.kinship_can_supply_an_additional_ground_for_an_obligation_of_reverence closeKin owesReverence standingDebt relative family piety obligation

/-- II-II.154.9, ad 1. Aquinas explains the emphatic use by appealing to household proximity and the special intensity he attributes to the appetite. The naming inference depends on these assessments and an interpretive premise about the word. -/
theorem the_special_application_of_a_privative_name_depends_on_aquinas_assigning_distinctive_intensity_and_opportunity_to_its_case
    {R : Type}
    (frequentProximity markedIntensity emphaticName : R → Prop)
    (kinshipCase : R)
    (household : frequentProximity kinshipCase)
    (authorAssessment : markedIntensity kinshipCase)
    (usage : ∀ r, frequentProximity r → markedIntensity r → emphaticName r) :
    emphaticName kinshipCase := usage kinshipCase household authorAssessment

/-- II-II.154.9, ad 2. Aquinas argues that affinity is mediated by a blood relationship and that the same ground can therefore apply. A worked example uses the numerical transfer rule from Lombard IV.41 c.1. Under Lombard’s premises any degree-based predicate has exactly the corresponding values at the first, second and third affinal degrees. These numerical examples belong to Lombard’s illustration. -/
theorem a_degree_based_rule_applies_to_affinal_relatives_through_the_corresponding_blood_relationship_in_lombards_worked_example
    {P : Type}
    (sister nephew grandchild : P)
    (degreeBySpouse affinityDegree : P → Nat)
    (norm : Nat → Prop)
    (transfer : ∀ p, affinityDegree p = degreeBySpouse p)
    (first : degreeBySpouse sister = 1)
    (second : degreeBySpouse nephew = 2)
    (third : degreeBySpouse grandchild = 3) :
    (norm (affinityDegree sister) ∧ norm (affinityDegree nephew) ∧ norm (affinityDegree grandchild)) ↔ (norm 1 ∧ norm 2 ∧ norm 3) := by
  obtain ⟨one, two, three⟩ := Lombard.the_one_flesh_affinity_rule_assigns_the_spouses_relatives_the_corresponding_degrees_without_making_them_blood_relatives sister nephew grandchild degreeBySpouse affinityDegree transfer first second third
  rw [one,two,three]

/-- II-II.154.9, ad 3. Aquinas distinguishes immediate descent from relatives joined through further links and cites Augustine on the different status of marriage between siblings in a narrative of early necessity and under later prohibition. The formal map tracks two legal periods for one grade without revising the rule for the other. -/
theorem the_claim_of_an_intrinsic_immediate_obligation_leaves_the_extent_of_some_more_remote_restrictions_open_to_historical_determination
    {D T : Type}
    (forbidden : D → T → Prop)
    (immediate remote : D)
    (early later : T)
    (immediateRule : ∀ t, forbidden immediate t)
    (earlyCase : ¬ forbidden remote early)
    (laterCase : forbidden remote later) :
    (forbidden immediate early ∧ forbidden immediate later) ∧ (¬ forbidden remote early ∧ forbidden remote later) := ⟨⟨immediateRule early,immediateRule later⟩,earlyCase,laterCase⟩

end Aquinas.TheMaritalPromiseFamilyReverenceAndTransmittedDegreesOfAffinityDisputed
