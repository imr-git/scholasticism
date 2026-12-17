import Scholasticism.Aquinas.ReasonForesightAndCircumstanceDisputed
import Scholasticism.Aquinas.PrudenceInCommunities

namespace Aquinas.FormsOfCivicAndHouseholdPrudenceDisputed

/-- II-II.50.1, arg. 1. The objector invokes the guardian of justice and treats direction by justice as excluding direction by prudence. -/
theorem the_argument_from_the_rulers_charge_to_preserve_justice_assumes_exclusive_assignment_to_one_virtue
    {O : Type}
    (guardsJustice requiresJustice requiresPrudence : O → Prop)
    (office : O)
    (ethics : guardsJustice office)
    (attribution : ∀ x, guardsJustice x → requiresJustice x)
    (exclusion : ∀ x, requiresJustice x → ¬ requiresPrudence x) :
    ¬ requiresPrudence office := exclusion office (attribution office ethics)

/-- II-II.50.1, arg. 2. If a virtue had to be named for every form once named for any one, one form lacking a corresponding name would invalidate the proposed royal name. -/
theorem the_objection_from_six_polities_assumes_a_separate_corresponding_species_for_each_constitutional_name
    {F : Type}
    (separatelyNamed : F → Prop)
    (kingship aristocracy : F)
    (absence : ¬ separatelyNamed aristocracy)
    (symmetry : separatelyNamed kingship → ∀ f, separatelyNamed f) :
    ¬ separatelyNamed kingship := fun h => absence (symmetry h aristocracy)

/-- II-II.50.1, arg. 3. The objection appeals to legislation by other governments and by a people. Such an instance refutes exclusive attribution of legislating to a monarch. -/
theorem nonroyal_legislation_refutes_the_claim_that_every_lawmaker_is_a_king
    {P : Type}
    (legislates king : P → Prop)
    (assembly : P)
    (isidore : legislates assembly ∧ ¬ king assembly) :
    ¬ (∀ p, legislates p → king p) := fun h => isidore.2 (h assembly isidore.1)

/-- II-II.50.1, s. c.. The opposing citation connects the ruler’s characteristic virtue with a special exercise of practical direction. -/
theorem the_politics_assigns_prudence_as_an_excellence_of_the_ruling_office
    {O : Type}
    (governs directsCommonGood : O → Prop)
    (politicalOffice : O)
    (politics : governs politicalOffice)
    (reading : ∀ o, governs o → directsCommonGood o) :
    ∃ x, governs x ∧ directsCommonGood x := ⟨politicalOffice, politics, reading politicalOffice politics⟩

/-- II-II.50.1, ad 1. The reply combines Jeremiah 23 with the distinction of direction and execution. It reuses the previous proposition on a common end and different formal roles. -/
theorem jeremiahs_joint_attribution_of_wise_governance_and_justice_does_not_identify_their_distinct_offices
    {H E F : Type}
    (civicEnd : H → E)
    (formalRole : H → F)
    (prudence justice : H)
    (jeremiahReading : civicEnd prudence = civicEnd justice)
    (directionAndExecution : formalRole prudence ≠ formalRole justice) :
    civicEnd prudence = civicEnd justice ∧ prudence ≠ justice := Aquinas.PrudenceInTheHouseholdAndCityDisputed.legal_justice_and_political_prudence_can_share_a_common_good_while_retaining_different_formal_roles civicEnd formalRole prudence justice jeremiahReading directionAndExecution

/-- II-II.50.1, ad 2. Aquinas attaches the name to the form he calls best by Aristotle’s ranking, extends it to other right regimes, and excludes regimes he calls contrary to virtue. The historical ranking is not proved by this scope distinction. -/
theorem the_name_royal_can_cover_another_rightly_ordered_government_while_excluding_a_perverted_government
    {F : Type}
    (justRegime coveredByRoyalName : F → Prop)
    (otherRight corrupt : F)
    (distinction : justRegime otherRight ∧ ¬ justRegime corrupt)
    (scope : ∀ f, coveredByRoyalName f ↔ justRegime f) :
    coveredByRoyalName otherRight ∧ ¬ coveredByRoyalName corrupt := ⟨(scope otherRight).2 distinction.1, fun h => distinction.2 ((scope corrupt).1 h)⟩

/-- II-II.50.1, ad 3. The reply explains how naming the office by its chief act can include a holder who shares the legislative function. -/
theorem the_name_derived_from_legislation_can_apply_to_another_holder_of_that_public_function
    {P : Type}
    (legislates sharesGoverningFunction : P → Prop)
    (otherHolder : P)
    (enactment : legislates otherHolder)
    (participation : ∀ p, legislates p → sharesGoverningFunction p) :
    ∃ p, legislates p ∧ sharesGoverningFunction p := ⟨otherHolder, enactment, participation otherHolder enactment⟩

/-- II-II.50.2, arg. 1. The objection takes the civic genus containing royal government as the very item allegedly sharing a division with it. -/
theorem the_objection_about_a_part_and_its_whole_reads_the_name_political_at_the_same_level_in_both_uses
    {H : Type}
    (underGenus coordinate : H → H → Prop)
    (royal political : H)
    (inclusion : underGenus royal political)
    (division : ∀ x y, underGenus x y → ¬ coordinate x y) :
    ¬ coordinate royal political := division royal political inclusion

/-- II-II.50.2, arg. 2. The objection stresses that the command and the citizen’s action concern the same deed. -/
theorem identical_public_business_identifies_rulers_and_citizens_habits_only_under_a_purely_material_criterion
    {H A : Type}
    (deed : H → A)
    (royal civic : H)
    (sharedAct : deed royal = deed civic)
    (materialCriterion : ∀ x y, deed x = deed y → x = y) :
    royal = civic := materialCriterion royal civic sharedAct

/-- II-II.50.2, arg. 3. The objection relies on general prudence’s sufficiency for an individual and treats this as sufficiency for all a citizen does. -/
theorem individual_self_direction_exhausts_the_citizens_tasks_only_if_every_end_of_a_citizen_is_private
    {E : Type}
    (civic privateGoal selfDirectionSuffices : E → Prop)
    (restriction : ∀ e, civic e → privateGoal e)
    (adequacy : ∀ e, privateGoal e → selfDirectionSuffices e) :
    ∀ e, civic e → selfDirectionSuffices e := fun e h => adequacy e (restriction e h)

/-- II-II.50.2, s. c.. The contrary distinguishes giving general laws from practical decisions about civic particulars by the scope through which they are considered. -/
theorem aristotles_distinction_between_legislation_and_civic_particulars_supplies_two_different_objects_of_direction
    {H S : Type}
    (scope : H → S)
    (legislation particularPolitics : H)
    (general particular : S)
    (ethics : scope legislation = general ∧ scope particularPolitics = particular)
    (distinction : general ≠ particular) :
    legislation ≠ particularPolitics := fun h => distinction (ethics.1.symm.trans ((congrArg scope h).trans ethics.2))

/-- II-II.50.2, ad 1. Aquinas’s logical analogy concerns a species retaining a generic name. A second member of the genus that lacks the narrower property refutes coextension. -/
theorem retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain
    {H : Type}
    (broadPolitical narrowPolitical : H → Prop)
    (legislativeOffice : H)
    (otherMember : broadPolitical legislativeOffice ∧ ¬ narrowPolitical legislativeOffice) :
    ¬ (∀ h, broadPolitical h ↔ narrowPolitical h) := fun h => otherMember.2 ((h legislativeOffice).1 otherMember.1)

/-- II-II.50.2, ad 2. The reply applies the formal-object distinction to the ruler’s wider view and the citizen’s task in a particular office. -/
theorem the_same_deed_under_a_general_directive_and_a_particular_citizens_office_can_specify_different_habits
    {H A F : Type}
    (deed : H → A)
    (scope : H → F)
    (ruler citizen : H)
    (commonDeed : deed ruler = deed citizen)
    (generalAndParticular : scope ruler ≠ scope citizen) :
    deed ruler = deed citizen ∧ ruler ≠ citizen := Aquinas.PrudenceInAction.different_formal_objects_distinguish_prudence_from_another_intellectual_habit deed scope ruler citizen commonDeed generalAndParticular

/-- II-II.50.2, ad 3. The reply distinguishes one person acting for a private good and acting for a common good. The prior proof about scope exhibits a public end outside the restricted range. -/
theorem a_public_end_for_self_direction_can_exceed_the_range_of_private_concern
    {E : Type}
    (civicOffice privateConcern : E → Prop)
    (commonGood : E)
    (publicAct : civicOffice commonGood)
    (beyondIndividual : ¬ privateConcern commonGood) :
    ¬ (∀ e, civicOffice e → privateConcern e) := Aquinas.PrudenceInCommunities.governance_of_a_whole_community_extends_to_more_than_a_private_end civicOffice privateConcern commonGood publicAct beyondIndividual

/-- II-II.50.3, arg. 1. The objection reads wealth as the whole end of economics and then contrasts it with the good of living well. -/
theorem the_objection_about_wealth_treats_an_instrument_of_the_household_as_its_ultimate_end
    {H E : Type}
    (endOf : H → E)
    (household : H)
    (wealth livingWell : E)
    (ethicsReading : endOf household = wealth)
    (differentGoods : wealth ≠ livingWell) :
    endOf household ≠ livingWell := fun h => differentGoods (ethicsReading.symm.trans h)

/-- II-II.50.3, arg. 2. The objector relies on a person skillful at household affairs without moral virtue and applies a necessary condition of unqualified prudence. -/
theorem a_skillful_household_manager_outside_virtue_yields_the_objection_under_an_unrestricted_account_of_household_prudence
    {P : Type}
    (managesParticulars virtuous completelyPrudent : P → Prop)
    (manager : P)
    (reported : managesParticulars manager ∧ ¬ virtuous manager)
    (criterion : ∀ p, completelyPrudent p → virtuous p) :
    ¬ (∀ p, managesParticulars p → completelyPrudent p) := fun h => reported.2 (criterion manager (h manager reported.1))

/-- II-II.50.3, arg. 3. The objection argues from an analogous distinction of ruler and subject within a household and the absence of a separate paternal species. -/
theorem the_objection_from_paternal_authority_assumes_every_household_office_requires_a_separately_named_species
    {H : Type}
    (namedSpecies : H → Prop)
    (household paternal : H)
    (absence : ¬ namedSpecies paternal)
    (analogy : namedSpecies household → namedSpecies paternal) :
    ¬ namedSpecies household := fun h => absence (analogy h)

/-- II-II.50.3, s. c.. The contrary cites Aristotle’s classification of forms of government over a plurality, and its enumeration has a household member. -/
theorem the_ethics_lists_household_direction_alongside_legal_and_civic_direction
    {H : Type}
    (governsSeveral householdKind : H → Prop)
    (economics : H)
    (ethics : governsSeveral economics ∧ householdKind economics) :
    ∃ h, governsSeveral h ∧ householdKind h := ⟨economics, ethics⟩

/-- II-II.50.3, ad 1. Aquinas treats wealth as an instrument for living well in a household. The earlier argument about wealth applies to natural goods supporting life and exchange goods serving such goods. -/
theorem wealth_serving_household_life_is_instrumental_under_the_earlier_account_of_natural_and_artificial_wealth
    {G : Type}
    (subordinate : G → G → Prop)
    (natural artificial : G → Prop)
    (householdLife resource : G)
    (support : ∀ g, natural g → subordinate g householdLife)
    (exchange : ∀ g, artificial g → ∃ n, natural n ∧ subordinate g n)
    (wealth : natural resource ∨ artificial resource) :
    ¬ Aquinas.MoralCandidates.Final subordinate resource := Aquinas.MoralCandidates.wealth_instrumental subordinate natural artificial householdLife support exchange wealth

/-- II-II.50.3, ad 2. The reply distinguishes functionally successful management of some matters from the virtuous life of living together well. -/
theorem competence_at_one_household_task_does_not_suffice_for_the_good_of_the_household_as_a_whole
    {P : Type}
    (managesParticulars virtuous householdFlourishing : P → Prop)
    (manager : P)
    (caseReported : managesParticulars manager ∧ ¬ virtuous manager)
    (sharedLife : ∀ p, householdFlourishing p → virtuous p) :
    managesParticulars manager ∧ ¬ householdFlourishing manager := ⟨caseReported.1, fun h => caseReported.2 (sharedLife manager h)⟩

/-- II-II.50.3, ad 3. Aquinas’s comparison of the father with the king is limited by the scope of authority he ascribes to each office. -/
theorem a_similarity_between_domestic_and_civic_office_need_not_extend_to_equal_jurisdiction
    {H : Type}
    (directsHousehold hasFullCivicJurisdiction : H → Prop)
    (domesticOffice : H)
    (direction : directsHousehold domesticOffice)
    (limited : ¬ hasFullCivicJurisdiction domesticOffice) :
    ¬ (∀ h, directsHousehold h → hasFullCivicJurisdiction h) := fun h => limited (h domesticOffice direction)

/-- II-II.50.4, arg. 1. The objector classifies the field as art and treats this designation as excluding consideration under the public good. -/
theorem the_objection_from_art_excludes_public_prudence_only_under_an_exclusive_classification
    {O : Type}
    (craft civicPrudence : O → Prop)
    (office : O)
    (technicalReading : craft office)
    (exclusive : ∀ x, craft x → ¬ civicPrudence x) :
    ¬ civicPrudence office := exclusive office technicalReading

/-- II-II.50.4, arg. 2. The objection compares public protection with commerce and other occupations under civic governance, treating their common subordination as exhaustive. -/
theorem the_analogy_with_other_civic_occupations_treats_subordination_to_public_government_as_sufficient_for_the_same_classification
    {O : Type}
    (civicOccupation specialPrudence : O → Prop)
    (craft protection : O)
    (shared : civicOccupation craft ∧ civicOccupation protection)
    (craftCase : ¬ specialPrudence craft)
    (analogy : ∀ x y, civicOccupation x → civicOccupation y → (specialPrudence x ↔ specialPrudence y)) :
    ¬ specialPrudence protection := fun h => craftCase ((analogy craft protection shared.1 shared.2).2 h)

/-- II-II.50.4, arg. 3. The objector reasons from the importance of courage to a virtue classification. The exclusion of prudence needs an additional premise. -/
theorem the_contribution_of_courage_does_not_exclude_prudential_direction_without_an_exclusivity_premise
    {O : Type}
    (needsCourage needsPrudence : O → Prop)
    (office : O)
    (courage : needsCourage office)
    (exclusivity : ∀ x, needsCourage x → ¬ needsPrudence x) :
    ¬ needsPrudence office := exclusivity office courage

/-- II-II.50.4, s. c.. The opposing authority cites Proverbs 24 to assign counsel to public responsibility. The formal consequence concerns accountability of deliberation under the virtue of prudence. -/
theorem the_contrary_in_proverbs_places_public_responsibility_under_the_norm_of_counsel
    {O : Type}
    (callsForCounsel directedByPrudence : O → Prop)
    (publicOffice : O)
    (proverbs : callsForCounsel publicOffice)
    (virtue : ∀ x, callsForCounsel x → directedByPrudence x) :
    directedByPrudence publicOffice := virtue publicOffice proverbs

/-- II-II.50.4, ad 1. Aquinas distinguishes the craft aspect of a public responsibility from its moral direction toward the common good. -/
theorem a_technical_aspect_and_an_order_to_the_common_good_can_belong_to_the_same_public_office
    {O : Type}
    (hasTechnicalAspect orderedToCommonGood underPrudence : O → Prop)
    (office : O)
    (aspects : hasTechnicalAspect office ∧ orderedToCommonGood office)
    (directiveRole : ∀ x, orderedToCommonGood x → underPrudence x) :
    hasTechnicalAspect office ∧ underPrudence office := ⟨aspects.1, directiveRole office aspects.2⟩

/-- II-II.50.4, ad 2. The reply distinguishes these offices by the scope of the good for which each bears responsibility. -/
theorem the_whole_common_good_can_differentiate_a_public_protective_office_from_one_ordered_to_a_particular_utility
    {O E : Type}
    (endOf : O → E)
    (publicProtection particularBusiness : O)
    (commonGood particularUtility : E)
    (publicEnd : endOf publicProtection = commonGood)
    (localEnd : endOf particularBusiness = particularUtility)
    (scope : commonGood ≠ particularUtility) :
    publicProtection ≠ particularBusiness := fun h => scope (publicEnd.symm.trans ((congrArg endOf h).trans localEnd))

/-- II-II.50.4, ad 3. Aquinas distinguishes the direction of a public duty from the courage needed by the person fulfilling it. -/
theorem the_virtue_of_courage_in_execution_and_the_virtue_of_prudence_in_direction_can_both_be_relevant
    {O A : Type}
    (directs carriesOut : O → A → Prop)
    (prudence courage : O)
    (duty : A)
    (direction : directs prudence duty)
    (fulfillment : carriesOut courage duty) :
    ∃ a, directs prudence a ∧ carriesOut courage a := ⟨duty, direction, fulfillment⟩

end Aquinas.FormsOfCivicAndHouseholdPrudenceDisputed
