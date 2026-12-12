import Scholasticism.Aquinas.TheMaritalPromiseFamilyReverenceAndTransmittedDegreesOfAffinityDisputed

namespace Aquinas.SacrilegeAndThePremisesOfAquinasTeleologicalRankingDisputed

/-- II-II.154.10, arg. 1. The objection invokes the prior classification of sacrilege under irreligion. It needs the two genera to be exclusive in the relevant respect. Aquinas’s earlier account permits both the ordinary wrong and the added relation to what is consecrated. -/
theorem the_objection_from_two_genera_requires_that_no_one_act_can_be_described_under_both_formal_grounds
    {A : Type}
    (breachOfChastity affectsDedication sacrilege : A → Prop)
    (act : A)
    (first : breachOfChastity act)
    (second : affectsDedication act)
    (sacred : ∀ a, affectsDedication a → sacrilege a) :
    ∃ a, breachOfChastity a ∧ sacrilege a := Aquinas.KindsAndObjectsOfSexualWrong.violation_of_a_religious_dedication_can_add_a_sacrilegious_aspect breachOfChastity affectsDedication sacrilege act first second sacred

/-- II-II.154.10, arg. 2. The objection invokes a canonical enumeration. The inference requires the list to enumerate features a case acquires through a second end alongside descriptions given by the immediate object. -/
theorem omission_from_a_list_of_intrinsic_species_does_not_exclude_an_additional_sacrilegious_description
    {A : Type}
    (independentEntry additionalAspect : A → Prop)
    (sacrilege : A)
    (canonicalList : ¬ independentEntry sacrilege)
    (contextual : additionalAspect sacrilege) :
    ¬ (∀ a, additionalAspect a → independentEntry a) := fun h => canonicalList (h sacrilege contextual)

/-- II-II.154.10, arg. 3. The objection draws an exclusion from the fact that other vices also concern sacred objects on occasion. Cases of different ordinary kinds all involving a sacred wrong defeat uniqueness of the material kind. -/
theorem wrongdoing_around_other_sacred_things_allows_more_than_one_kind_of_sacrilegious_act
    {A K : Type}
    (sacrilegious : A → Prop)
    (ordinaryKind : A → K)
    (first second : A)
    (sacred : sacrilegious first ∧ sacrilegious second)
    (kinds : ordinaryKind first ≠ ordinaryKind second) :
    ¬ (∀ a b, sacrilegious a → sacrilegious b → ordinaryKind a = ordinaryKind b) := fun h => kinds (h first second sacred.1 sacred.2)

/-- II-II.154.10, s. c.. The contrary uses an Augustinian comparison between covetousness and desire. Aquinas’s account of sacred things explains the added obligation of reverence on the premise that an object has been assigned to divine worship. -/
theorem augustines_analogy_between_boundaries_of_property_and_conduct_assumes_an_additional_respect_of_sacred_dedication
    {G : Type}
    (assigned sacred owedReverence : G → Prop)
    (dedicated : G)
    (dedication : assigned dedicated)
    (use : ∀ g, assigned g → sacred g)
    (respect : ∀ g, sacred g → owedReverence g) :
    owedReverence dedicated := Aquinas.SacredThingsAndReverence.dedication_to_divine_worship_grounds_the_reverence_due_a_sacred_thing assigned sacred owedReverence dedicated dedication use respect

/-- II-II.154.10, ad 1. Aquinas places a particular form of sexual wrongdoing under irreligion when its further end or object concerns worship. The earlier comparison in q.99 shows why the same material description leaves that additional aspect undecided. -/
theorem a_shared_material_description_can_receive_a_second_formal_description_by_reference_to_the_sacred
    {A D : Type}
    (description : A → D)
    (violatesSacred : A → Prop)
    (dedicated ordinary : A)
    (material : description dedicated = description ordinary)
    (specialCase : violatesSacred dedicated)
    (ordinaryCase : ¬ violatesSacred ordinary) :
    ¬ (∀ a b, description a = description b → (violatesSacred a ↔ violatesSacred b)) := Aquinas.SacredThingsAndReverence.a_formal_ground_of_irreverence_can_distinguish_similar_material_acts description violatesSacred dedicated ordinary material specialCase ordinaryCase

/-- II-II.154.10, ad 2. The reply describes analogies of kinship, fidelity and guardianship in a religious setting. If two acts belong to different original categories while both violate a dedication, their sacrilegious description cannot pick out just one primary category. -/
theorem a_secondary_religious_wrong_can_overlap_several_of_the_canonical_categories
    {A K : Type}
    (violatesDedication : A → Prop)
    (category : A → K)
    (first second : A)
    (dedicated : violatesDedication first ∧ violatesDedication second)
    (different : category first ≠ category second) :
    ¬ (∀ a b, violatesDedication a → violatesDedication b → category a = category b) := fun h => different (h first second dedicated.1 dedicated.2)

/-- II-II.154.10, ad 3. Aquinas compares injury, taking sacred property and misuse of consecrated food with a breach of a religious dedication. The latter can have a special relation to chastity without making every sacrilege an instance of the same vice. -/
theorem differing_proximate_acts_can_each_violate_a_dedication_while_some_dedications_specifically_concern_chastity
    {A : Type}
    (violatesDedication concernsChastity : A → Prop)
    (vowedCase otherCase : A)
    (first : violatesDedication vowedCase ∧ concernsChastity vowedCase)
    (other : violatesDedication otherCase ∧ ¬ concernsChastity otherCase) :
    (∃ a, violatesDedication a ∧ concernsChastity a) ∧ ¬ (∀ a, violatesDedication a → concernsChastity a) := Aquinas.MoralGoodness.accidentally_conjoined_species_can_diverge violatesDedication concernsChastity vowedCase otherCase first other

/-- II-II.154.11, arg. 1. The objection relies on omission from a list. Aquinas answers by restricting the list’s intended domain. A case outside that restriction can be absent while belonging to the broader classification he proposes. -/
theorem a_canonical_list_with_a_restricted_domain_cannot_by_omission_settle_the_full_extension_of_the_medieval_category
    {A : Type}
    (listed classified : A → Prop)
    (caseAtIssue : A)
    (omission : ¬ listed caseAtIssue)
    (authorClass : classified caseAtIssue) :
    ¬ (∀ a, classified a → listed a) := fun h => omission (h caseAtIssue authorClass)

/-- II-II.154.11, arg. 2. The objection invokes Aristotle’s historical vocabulary. An intensified description and an ordinary description may concern the same matter even if the descriptors differ. This formal observation supplies no general evaluation of people or identities. -/
theorem aristotles_description_by_excess_would_exclude_the_common_subject_only_under_a_rule_that_different_degrees_have_different_matters
    {A M : Type}
    (matter : A → M)
    (extreme ordinary : A)
    (distinct : extreme ≠ ordinary)
    (shared : matter extreme = matter ordinary) :
    ¬ (∀ a b, a ≠ b → matter a ≠ matter b) := fun h => h extreme ordinary distinct shared

/-- II-II.154.11, arg. 3. The objection interprets the generic matter as requiring that generation could result from each act. Aquinas instead identifies enjoyment as what the agent seeks and separately applies his generative teleology. -/
theorem an_acts_capacity_for_generation_and_the_end_an_agent_actually_seeks_are_distinct_predicates
    {A : Type}
    (seeksPleasure generative : A → Prop)
    (caseAtIssue : A)
    (intention : seeksPleasure caseAtIssue)
    (biologicalCondition : ¬ generative caseAtIssue) :
    ¬ (∀ a, seeksPleasure a → generative a) := fun h => biologicalCondition (h caseAtIssue intention)

/-- II-II.154.11, s. c.. The contrary relies on the gloss’s reading of impurity in 2 Corinthians 12. Aquinas’s additional generative-order predicate narrows what he counts in this subclass. Paul’s word, the gloss, and the author’s teleological premise occupy different steps. -/
theorem a_gloss_on_second_corinthians_identifies_a_subclass_only_under_the_glosss_interpretation_of_the_pauline_term
    {A : Type}
    (genericFault violatesGenerativeOrder inSubclass : A → Prop)
    (other : A)
    (generic : genericFault other)
    (outside : ¬ violatesGenerativeOrder other)
    (criterion : ∀ a, inSubclass a → violatesGenerativeOrder a) :
    ∃ a, genericFault a ∧ ¬ inSubclass a := Aquinas.KindsAndObjectsOfSexualWrong.the_additional_natural_order_predicate_narrows_a_theological_classification genericFault violatesGenerativeOrder inSubclass other generic outside criterion

/-- II-II.154.11, ad 1. Aquinas replies that the list in the objection covers a restricted field. Under that interpretation, a case outside that field cannot be required among its listed items. -/
theorem a_restriction_on_which_classes_a_list_covers_explains_an_omission_without_making_the_list_internally_inconsistent
    {A : Type}
    (listed covered : A → Prop)
    (caseAtIssue : A)
    (scope : ∀ a, listed a → covered a)
    (exclusion : ¬ covered caseAtIssue) :
    ¬ listed caseAtIssue := fun h => exclusion (scope caseAtIssue h)

/-- II-II.154.11, ad 2. Aquinas reads Aristotle as placing what is called excess under the same general matter while distinguishing it from ordinary vice. The inference concerns classification by respect and rests on how he understands those terms. -/
theorem a_distinction_by_degree_or_excess_does_not_entail_a_change_of_matter
    {A M K : Type}
    (matter : A → M)
    (degree : A → K)
    (first second : A)
    (subjectMatter : matter first = matter second)
    (level : degree first ≠ degree second) :
    ¬ (∀ a b, matter a = matter b → degree a = degree b) := fun h => level (h first second subjectMatter)

/-- II-II.154.11, ad 3. Aquinas distinguishes the attraction he ascribes to the agent from his further claim about a natural end. A possibility of the first without the second breaks the implication from seeking pleasure to intending procreation. -/
theorem the_desired_end_can_be_present_where_the_biological_outcome_named_in_the_objection_is_absent
    {A : Type}
    (seeksPleasure intendsGeneration : A → Prop)
    (act : A)
    (intended : seeksPleasure act)
    (motive : ¬ intendsGeneration act) :
    ∃ a, seeksPleasure a ∧ ¬ intendsGeneration a := ⟨act,intended,motive⟩

/-- II-II.154.12, arg. 1. The objector ranks coercion and injustice according to the harm to another person. Aquinas’s subsequent priority argument uses a further theological criterion. Opposite rankings by different criteria are logically consistent. -/
theorem the_objection_from_injury_to_a_neighbor_uses_a_distinct_criterion_of_gravity
    {A : Type}
    (greaterPersonalInjury higherUnderTeleology : A → A → Prop)
    (first second : A)
    (injury : greaterPersonalInjury first second)
    (otherCriterion : ¬ higherUnderTeleology first second) :
    ¬ (∀ a b, greaterPersonalInjury a b → higherUnderTeleology a b) := fun h => otherCriterion (h first second injury)

/-- II-II.154.12, arg. 2. The objector gives priority to direct offense against worship. A second act described as offending God on another theological ground cannot be ranked from the common predicate alone. -/
theorem the_objection_from_sacrilege_requires_an_additional_rule_comparing_two_different_claims_of_offense_against_god
    {A : Type}
    (offendsGod : A → Prop)
    (graver : A → A → Prop)
    (sacrilege other : A)
    (shared : offendsGod sacrilege ∧ offendsGod other)
    (noInference : ¬ graver sacrilege other) :
    ¬ (∀ a b, offendsGod a → offendsGod b → graver a b) := fun h => noInference (h sacrilege other shared.1 shared.2)

/-- II-II.154.12, arg. 3. The objection argues from the order of charity toward relatives. Its conclusion about the ranking of unlike wrongs needs a rule carrying closeness of the persons into the comparison of the respective objects. -/
theorem kinship_closeness_yields_a_comparative_ranking_only_if_that_is_the_relevant_order_of_goods
    {A : Type}
    (harmsCloserRelative graver : A → A → Prop)
    (first second : A)
    (kin : harmsCloserRelative first second)
    (measure : ∀ a b, harmsCloserRelative a b → graver a b) :
    graver first second := measure first second kin

/-- II-II.154.12, arg. 4. The objector presses an internal comparison among the acts Aquinas groups together. The author replies using a different criterion, misuse versus omission. The two criteria can order cases differently. -/
theorem a_ranking_by_absence_of_a_feature_need_not_be_a_ranking_by_misuse_of_an_object
    {A : Type}
    (lacksMoreOfUse greaterMisuse : A → A → Prop)
    (first second : A)
    (firstCriterion : lacksMoreOfUse first second)
    (secondCriterion : ¬ greaterMisuse first second) :
    ¬ (∀ a b, lacksMoreOfUse a b → greaterMisuse a b) := fun h => secondCriterion (h first second firstCriterion)

/-- II-II.154.12, s. c.. The contrary cites Augustine. The ranking follows in Aquinas’s account given that the act violates what he treats as a principle, that the dependent order is thereby affected, and that the comparison gives such violations priority. The proof establishes the conditional structure. -/
theorem the_rank_attributed_to_augustine_can_be_derived_only_after_assigning_priority_to_the_principle_aquinas_invokes
    {A : Type}
    (violatesPrinciple underminesDependent higherByCriterion : A → Prop)
    (caseAtIssue : A)
    (authorAssignment : violatesPrinciple caseAtIssue)
    (dependence : ∀ a, violatesPrinciple a → underminesDependent a)
    (norm : ∀ a, underminesDependent a → higherByCriterion a) :
    higherByCriterion caseAtIssue := Aquinas.KindsAndObjectsOfSexualWrong.the_authors_ranking_depends_on_a_priority_assigned_to_principles violatesPrinciple underminesDependent higherByCriterion caseAtIssue authorAssignment dependence norm

/-- II-II.154.12, ad 1. Aquinas invokes Augustine on the author of nature. His inference needs both a divine institution premise and the attribution of a violation in the particular case. The theorem does not infer either premise from a person’s identity. -/
theorem the_inference_to_an_offense_against_god_depends_on_the_doctrine_that_god_established_the_order_at_issue
    {A O : Type}
    (violates : A → O → Prop)
    (institutedByGod : O → Prop)
    (offenseOnAuthorsAccount : A → Prop)
    (act : A)
    (purportedOrder : O)
    (institution : institutedByGod purportedOrder)
    (classification : violates act purportedOrder)
    (theologicalRule : ∀ a obj, institutedByGod obj → violates a obj → offenseOnAuthorsAccount a) :
    offenseOnAuthorsAccount act := theologicalRule act purportedOrder institution classification

/-- II-II.154.12, ad 2. Aquinas distinguishes the order he regards as given in human nature from a subsequent sacred dedication and assigns the first priority. Relative priority of the orders yields relative gravity only under a stated normative transfer rule. -/
theorem the_precedence_given_to_natural_over_superadded_order_is_an_explicit_premise_of_aquinass_comparison_with_sacrilege
    {A O : Type}
    (orderAtIssue : A → O)
    (prior : O → O → Prop)
    (rankedAbove : A → A → Prop)
    (first sacrilege : A)
    (metaphysics : prior (orderAtIssue first) (orderAtIssue sacrilege))
    (ranking : ∀ a b, prior (orderAtIssue a) (orderAtIssue b) → rankedAbove a b) :
    rankedAbove first sacrilege := ranking first sacrilege metaphysics

/-- II-II.154.12, ad 3. Aquinas claims that the nature shared by a species is closer to an individual than any other individual is. The comparison of offenses depends on giving that kind of closeness normative priority over the interpersonal relation. -/
theorem priority_of_shared_specific_nature_over_an_individual_tie_is_a_further_premise_in_aquinass_ranking
    {G : Type}
    (closerInNature normativelyPrior : G → G → Prop)
    (commonNature particularTie : G)
    (aquinas : closerInNature commonNature particularTie)
    (ranking : ∀ a b, closerInNature a b → normativelyPrior a b) :
    normativelyPrior commonNature particularTie := ranking commonNature particularTie aquinas

/-- II-II.154.12, ad 4. Aquinas orders his historical categories using additional distinctions about what he regards as misuse. His appeal to a gloss on Genesis 37 supplies an interpretation of the accusation in the narrative. The comparative conclusion requires a priority premise and does not follow from a bare description of an omission. -/
theorem the_final_subdivision_depends_on_preferring_a_measure_of_misuse_to_one_of_omission
    {A : Type}
    (moreMisuse moreOmission rankedAbove : A → A → Prop)
    (first second : A)
    (misuse : moreMisuse first second)
    (omission : moreOmission second first)
    (priority : ∀ a b, moreMisuse a b → rankedAbove a b) :
    rankedAbove first second ∧ moreOmission second first := ⟨priority first second misuse,omission⟩

end Aquinas.SacrilegeAndThePremisesOfAquinasTeleologicalRankingDisputed
