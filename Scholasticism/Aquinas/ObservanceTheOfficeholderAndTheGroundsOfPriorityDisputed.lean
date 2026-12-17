import Scholasticism.Aquinas.TwoGroundsOfHonorAndDiscerningAParentsNeedDisputed
import Scholasticism.Aquinas.ObservanceAndOffice

namespace Aquinas.ObservanceTheOfficeholderAndTheGroundsOfPriorityDisputed

/-- II-II.102.1, arg. 1. The objector points out that parents have dignity and can receive honor. To identify virtues by this overlap one must infer the same formal ground from the same recipient. -/
theorem overlapping_recipients_of_piety_and_observance_do_not_by_themselves_identify_the_two_virtues
    {V R : Type}
    (honors : V → R → Prop)
    (piety observance : V)
    (parent : R)
    (filial : honors piety parent)
    (dignity : honors observance parent)
    (identityRule : ∀ v w r, honors v r → honors w r → v = w) :
    piety = observance := identityRule piety observance parent filial dignity

/-- II-II.102.1, arg. 2. The objector argues that learning and virtue do not each generate a distinct virtue of honor. Its analogy to office depends upon treating the kinds of excellence as equivalent for this purpose. -/
theorem the_comparison_of_office_with_learning_assumes_the_same_ground_of_personal_excellence_and_governance
    {G : Type}
    (supportsDistinctVirtue : G → Prop)
    (knowledge office : G)
    (knowledgeCase : ¬ supportsDistinctVirtue knowledge)
    (equivalence : supportsDistinctVirtue office → supportsDistinctVirtue knowledge) :
    ¬ supportsDistinctVirtue office := fun h => knowledgeCase (equivalence h)

/-- II-II.102.1, arg. 3. Romans 13 supplies examples of obligations owed to officeholders. The objection needs a claim about every debt under observance before it can identify that virtue with legally enforced repayment. -/
theorem some_official_dues_are_enforceable_but_the_objection_needs_all_the_debts_of_observance_to_be_enforceable
    {A : Type}
    (owedToOffice legallyDue : A → Prop)
    (tribute moralRecognition : A)
    (tributeDue : owedToOffice tribute ∧ legallyDue tribute)
    (moral : owedToOffice moralRecognition ∧ ¬ legallyDue moralRecognition) :
    (∃ a, owedToOffice a ∧ legallyDue a) ∧ ¬ (∀ a, owedToOffice a → legallyDue a) := ⟨⟨tribute, tributeDue⟩, fun h => moral.2 (h moralRecognition moral.1)⟩

/-- II-II.102.1, s. c.. In the contrary Aquinas relies on Cicero’s division. The classification of the distinct entries as special virtues is an explicit premise in passing from the list to the conclusion. -/
theorem ciceros_coordinate_listing_classifies_observance_among_distinct_parts_of_justice
    {V : Type}
    (listedAmongParts specialVirtue : V → Prop)
    (observance : V)
    (cicero : listedAmongParts observance)
    (division : ∀ v, listedAmongParts v → specialVirtue v) :
    specialVirtue observance := division observance cicero

/-- II-II.102.1, ad 1. Aquinas explicitly refers to the preceding article’s distinction between proper and preeminent use. The difference between transcendent and proximate principles preserves the distinction of religion and piety that supplies his analogy for piety and observance. -/
theorem the_higher_use_of_the_name_does_not_identify_the_distinct_virtues_of_religion_and_piety
    {V G : Type}
    (formalGround : V → G)
    (religion piety : V)
    (transcendent proximate : G)
    (divine : formalGround religion = transcendent)
    (familial : formalGround piety = proximate)
    (difference : transcendent ≠ proximate) :
    religion ≠ piety := Aquinas.TwoGroundsOfHonorAndDiscerningAParentsNeedDisputed.divine_and_familial_origins_can_ground_different_virtues_even_where_both_are_called_piety formalGround religion piety transcendent proximate divine familial difference

/-- II-II.102.1, ad 2. The reply distinguishes excellence in the person from being a principle of government for someone else. Learning may make a person suitable for office without being an appointment to it. -/
theorem being_learned_can_make_someone_fit_for_office_without_conferring_authority_over_others
    {P : Type}
    (learned fitForOffice governs : P → Prop)
    (scholar : P)
    (knowledge : learned scholar)
    (fitness : ∀ p, learned p → fitForOffice p)
    (lacksOffice : ¬ governs scholar) :
    fitForOffice scholar ∧ ¬ governs scholar := ⟨fitness scholar knowledge, lacksOffice⟩

/-- II-II.102.1, ad 3. Apply the prior analysis of annexed virtues to an officeholder and to ordinary social courtesy. -/
theorem an_officeholders_unrepayable_service_can_be_owed_to_another_without_meeting_strict_repayment
    (officeDebt courtesy : Aquinas.JusticeAndAnnexedVirtues.Debt)
    (other : officeDebt.towardAnother) (noEquivalent : ¬ officeDebt.equivalentReturn)
    (social : courtesy.towardAnother) (uncompelled : ¬ courtesy.legallyDue) :
    (officeDebt.towardAnother ∧ ¬ Aquinas.JusticeAndAnnexedVirtues.StrictJustice officeDebt) ∧
      (courtesy.towardAnother ∧ ¬ Aquinas.JusticeAndAnnexedVirtues.StrictJustice courtesy) :=
  Aquinas.JusticeAndAnnexedVirtues.an_obligation_to_another_can_fall_short_of_strict_repayment_in_two_ways
    officeDebt courtesy other noEquivalent social uncompelled

/-- II-II.102.2, arg. 1. The objector infers that cultus and honor denote the same acts. The wording that one honors those one cultivates yields only one direction unless supplemented by its converse. -/
theorem augustines_reference_to_honor_makes_the_second_term_redundant_only_on_an_exhaustive_definition
    {A : Type}
    (cultus honor : A → Prop)
    (first : ∀ a, cultus a → honor a)
    (converse : ∀ a, honor a → cultus a) :
    ∀ a, cultus a ↔ honor a := fun a => ⟨first a, converse a⟩

/-- II-II.102.2, arg. 2. The objector says one owes due service only to one’s own superiors. The restricted sense of debt would exclude even an honorable officeholder lacking jurisdiction over the particular observer. -/
theorem the_objection_limits_what_is_due_to_officeholders_to_a_relation_of_subjection
    {P : Type}
    (hasJurisdiction recognitionDue : P → Prop)
    (foreignOfficial : P)
    (notSubject : ¬ hasJurisdiction foreignOfficial)
    (limit : ∀ p, recognitionDue p → hasJurisdiction p) :
    ¬ recognitionDue foreignOfficial := fun h => notSubject (limit foreignOfficial h)

/-- II-II.102.2, arg. 3. The objector lists fear, obedience, tribute, and honor. A list of these debts would refute a two-term division if an item lay outside both headings rather than falling under a heading. -/
theorem the_list_in_romans_and_hebrews_challenges_an_exhaustive_narrow_reading_of_honor_and_service
    {D : Type}
    (due includedUnderHonorOrService : D → Prop)
    (tribute : D)
    (romans : due tribute)
    (outsideAssumed : ¬ includedUnderHonorOrService tribute) :
    ¬ (∀ d, due d → includedUnderHonorOrService d) := fun h => outsideAssumed (h tribute romans)

/-- II-II.102.2, s. c.. The contrary invokes the conjunction in Cicero’s definition. The two claims attach to the same recipient on the premise that the person has the relevant standing. -/
theorem ciceros_account_assigns_honor_and_cultus_to_people_of_rank
    {P : Type}
    (dignity owedHonor owedCultus : P → Prop)
    (official : P)
    (office : dignity official)
    (cicero : ∀ p, dignity p → owedHonor p ∧ owedCultus p) :
    owedHonor official ∧ owedCultus official := cicero official office

/-- II-II.102.2, ad 1. Aquinas uses cultus broadly for fitting acts that put a person in relation to another. An act of service beyond the expression of honor shows why the two words can appear together. -/
theorem cultus_includes_appropriate_service_in_addition_to_expressions_of_honor
    {A : Type}
    (fittingService cultus outwardHonor : A → Prop)
    (assistance : A)
    (service : fittingService assistance)
    (included : ∀ a, fittingService a → cultus a)
    (differentAct : ¬ outwardHonor assistance) :
    ¬ (∀ a, cultus a → outwardHonor a) := fun h => differentAct (h assistance (included assistance service))

/-- II-II.102.2, ad 2. Aquinas restricts compulsory obligations here to one’s own superiors and recognizes a moral debt toward other officeholders. An officeholder outside the observer’s jurisdiction distinguishes the two scopes. -/
theorem the_moral_debt_of_recognizing_an_office_can_extend_beyond_its_legal_jurisdiction
    {P : Type}
    (recognitionDue legallySubject : P → Prop)
    (official : P)
    (honesty : recognitionDue official)
    (outsideJurisdiction : ¬ legallySubject official) :
    ¬ (∀ p, recognitionDue p → legallySubject p) := fun h => outsideJurisdiction (h official honesty)

/-- II-II.102.2, ad 3. The reply places honor under rank, fear under coercive power, obedience under governance, and tribute under recompense for its work. Each attribution requires its own explanatory ground. -/
theorem rank_power_and_the_work_of_governing_supply_different_reasons_within_the_list_of_dues
    {G : Type}
    (groundOfHonor groundOfFear groundOfTribute : G → Prop)
    (rank authority work : G)
    (standing : groundOfHonor rank)
    (power : groundOfFear authority)
    (labor : groundOfTribute work) :
    (∃ g, groundOfHonor g) ∧ (∃ g, groundOfFear g) ∧ ∃ g, groundOfTribute g := ⟨⟨rank, standing⟩, ⟨authority, power⟩, work, labor⟩

/-- II-II.102.3, arg. 1. The objection compares the whole political community with a family as a part. To infer unconditional precedence one must transfer priority within government to every comparison with parenthood. -/
theorem a_princes_wider_public_jurisdiction_outranks_a_household_only_in_the_order_of_government
    {P : Type}
    (widerGovernment priorInEveryRespect : P → P → Prop)
    (prince parent : P)
    (polity : widerGovernment prince parent)
    (unrestricted : ∀ p q, widerGovernment p q → priorInEveryRespect p q) :
    priorInEveryRespect prince parent := unrestricted prince parent polity

/-- II-II.102.3, arg. 2. The objector ranks service of the common good above private ties. Inferring a ranking of two virtues requires classifying the particular service of the common good as observance under that description. -/
theorem the_objection_about_the_common_good_assigns_all_civic_service_to_observance
    {A : Type}
    (servesPublicGood exemplifiesObservance : A → Prop)
    (publicWork : A)
    (civic : servesPublicGood publicWork)
    (disputedClassification : ∀ a, servesPublicGood a → exemplifiesObservance a) :
    exemplifiesObservance publicWork := disputedClassification publicWork civic

/-- II-II.102.3, arg. 3. The objection takes the absolute worthiness of a virtuous person to determine every ranking of honor. That ordering would settle a particular child’s debt only if relationship played no independent role. -/
theorem the_argument_from_the_excellence_of_a_virtuous_person_needs_that_measure_to_exhaust_a_childs_own_debt
    {P : Type}
    (worthierAbsolutely owesMoreTo : P → P → Prop)
    (virtuousStranger parent : P)
    (excellence : worthierAbsolutely virtuousStranger parent)
    (onlyMeasure : ∀ p q, worthierAbsolutely p q → owesMoreTo p q) :
    owesMoreTo virtuousStranger parent := onlyMeasure virtuousStranger parent excellence

/-- II-II.102.3, s. c.. The contrary reads the placement of the command of parental honor immediately after the commands concerning worship as significant. Its inference from order of commandments to dignity of virtues is explicit. -/
theorem the_place_of_parental_honor_after_the_first_table_supports_the_contrarys_ranking_on_its_reading_of_order
    {V : Type}
    (followsInPrecepts followsInDignity : V → V → Prop)
    (piety religion : V)
    (orderOfCommands : followsInPrecepts piety religion)
    (significance : ∀ a b, followsInPrecepts a b → followsInDignity a b) :
    followsInDignity piety religion := significance piety religion orderOfCommands

/-- II-II.102.3, ad 1. The reply limits the political comparison to external rule. Within generation a parent is a particular source and God is the universal source on the theological premise of the reply. -/
theorem universal_external_governance_does_not_make_the_prince_the_principle_of_the_childs_generation
    {P : Type}
    (widerGovernment universalSourceOfBeing : P → Prop)
    (prince god : P)
    (polity : widerGovernment prince)
    (limited : ¬ universalSourceOfBeing prince)
    (creation : universalSourceOfBeing god) :
    (¬ (∀ p, widerGovernment p → universalSourceOfBeing p)) ∧ universalSourceOfBeing god := ⟨fun h => limited (h prince polity), creation⟩

/-- II-II.102.3, ad 2. The reply refers back to the answer’s classification. The official receives the service, yet the end served is the political common good. This provides a concrete case of civic piety. -/
theorem an_act_serving_the_common_good_through_an_official_can_belong_to_civic_piety
    {A P : Type}
    (servesOfficial : A → P → Prop)
    (promotesCommonGood belongsToCivicPiety : A → Prop)
    (work : A)
    (officer : P)
    (recipient : servesOfficial work officer)
    (endOfWork : promotesCommonGood work)
    (piety : ∀ a, promotesCommonGood a → belongsToCivicPiety a) :
    ∃ a, servesOfficial a officer ∧ belongsToCivicPiety a := Aquinas.ObservanceAndOffice.serving_an_official_for_the_country_can_belong_to_piety servesOfficial promotesCommonGood belongsToCivicPiety work officer recipient endOfWork piety

/-- II-II.102.3, ad 3. Aquinas distinguishes excellence considered in itself from the debt of the particular observer. Natural connection and benefits received can give parents priority for their own child in the very comparison where a virtuous stranger is worthier considered absolutely. -/
theorem absolute_dignity_and_a_particular_childs_debt_can_rank_the_same_two_recipients_differently
    {P : Type}
    (worthierAbsolutely priorForChild : P → P → Prop)
    (virtuousStranger parent : P)
    (excellence : worthierAbsolutely virtuousStranger parent)
    (connection : priorForChild parent virtuousStranger)
    (asymmetry : ∀ p q, priorForChild p q → ¬ priorForChild q p) :
    ¬ (∀ p q, worthierAbsolutely p q → priorForChild p q) := fun h => asymmetry parent virtuousStranger connection (h virtuousStranger parent excellence)

end Aquinas.ObservanceTheOfficeholderAndTheGroundsOfPriorityDisputed
