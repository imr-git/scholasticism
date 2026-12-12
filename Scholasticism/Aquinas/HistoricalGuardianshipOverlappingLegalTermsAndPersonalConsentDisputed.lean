import Scholasticism.Aquinas.TheGradingOfActsAndTheJudgmentRequiredForImputationInSleepDisputed

namespace Aquinas.HistoricalGuardianshipOverlappingLegalTermsAndPersonalConsentDisputed

/-- II-II.154.6, arg. 1. The objection assimilates stuprum to the case of two unmarried persons. An unmarried person outside the guardianship condition Aquinas assumes shows why that broader description does not determine his narrower category. -/
theorem being_unmarried_is_insufficient_to_identify_two_categories_when_one_has_an_additional_historical_status_condition
    {P : Type}
    (unmarried withinGuardianship : P → Prop)
    (individual : P)
    (civilCondition : unmarried individual)
    (otherStatus : ¬ withinGuardianship individual) :
    ¬ (∀ p, unmarried p → withinGuardianship p) := fun h => otherStatus (h individual civilCondition)

/-- II-II.154.6, arg. 2. The objection reads Ambrose as equating two species that the canonical division separates. A witness falling under a broad rhetorical application without sharing the strict legal feature suffices to distinguish the two uses. -/
theorem ambroses_broader_use_of_stuprum_need_not_have_the_extension_of_the_canons_narrower_term
    {A : Type}
    (broader strict : A → Prop)
    (caseAtIssue : A)
    (difference : broader caseAtIssue ∧ ¬ strict caseAtIssue) :
    ¬ (∀ a, broader a ↔ strict a) := Aquinas.FormsOfCivicAndHouseholdPrudenceDisputed.retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain broader strict caseAtIssue difference

/-- II-II.154.6, arg. 3. Aquinas’s objector cites a father’s claim under the legal order the article presupposes. The availability of one legal description leaves another possible when its separate elements are present. -/
theorem a_historical_action_for_injury_does_not_make_injustice_the_only_possible_description_of_the_wrong
    {A : Type}
    (sexualWrong legallyActionable : A → Prop)
    (double other : A)
    (combined : sexualWrong double ∧ legallyActionable double)
    (otherCase : sexualWrong other ∧ ¬ legallyActionable other) :
    (∃ a, sexualWrong a ∧ legallyActionable a) ∧ ¬ (∀ a, sexualWrong a → legallyActionable a) := Aquinas.MoralGoodness.accidentally_conjoined_species_can_diverge sexualWrong legallyActionable double other combined otherCase

/-- II-II.154.6, s. c.. The contrary appeals to the proper matter of the category. Aquinas adds the paternal guardianship and social impediment he assumes in the body of the article. The consequence is conditional on those features and the historical classification rule. -/
theorem the_strict_historical_category_depends_on_the_guardianship_and_added_injury_aquinas_assigns_to_it
    {A : Type}
    (guarded addedInjury historicalClass : A → Prop)
    (act : A)
    (custody : guarded act)
    (injury : addedInjury act)
    (ruleOfClass : ∀ a, guarded a → addedInjury a → historicalClass a) :
    historicalClass act := Aquinas.KindsAndObjectsOfSexualWrong.a_historical_social_condition_enters_the_authors_definition_of_stuprum guarded addedInjury historicalClass act custody injury ruleOfClass

/-- II-II.154.6, ad 1. Aquinas distinguishes being unmarried from being free of paternal authority. An example with the first predicate and with the historically assumed guardianship suffices for his narrow logical reply. -/
theorem absence_of_a_marriage_bond_does_not_entail_absence_of_every_status_a_medieval_institution_considered_relevant
    {P : Type}
    (married guarded : P → Prop)
    (individual : P)
    (unmarried : ¬ married individual)
    (historical : guarded individual) :
    ¬ (∀ p, ¬ married p → ¬ guarded p) := fun h => h individual unmarried historical

/-- II-II.154.6, ad 2. Aquinas’s reading of Ambrose points to the authority’s own explanation that what is impermissible for a wife is also impermissible for a husband. A general fidelity requirement under that citation applies to either spouse. -/
theorem ambroses_rebuke_treats_marital_fidelity_as_a_claim_on_the_husband_as_well_as_the_wife
    {P : Type}
    (boundToFidelity owesFidelity : P → Prop)
    (husband wife : P)
    (spouses : boundToFidelity husband ∧ boundToFidelity wife)
    (obligation : ∀ p, boundToFidelity p → owesFidelity p) :
    owesFidelity husband ∧ owesFidelity wife := ⟨obligation husband spouses.1,obligation wife spouses.2⟩

/-- II-II.154.6, ad 3. Aquinas distinguishes the wrong done to the woman through deception and the guardian’s separate historical claim in his reading of Exodus and Deuteronomy. The two claims have distinct bearers. Attributing a claim to a guardian does not extinguish the personal one. -/
theorem the_medieval_argument_identifies_an_injury_to_the_woman_herself_even_when_it_also_asserts_a_distinct_guardians_claim
    {A P : Type}
    (injured owedReparation : A → P → Prop)
    (incident : A)
    (person guardian : P)
    (parties : person ≠ guardian)
    (harms : injured incident person ∧ injured incident guardian)
    (justice : ∀ a p, injured a p → owedReparation a p) :
    person ≠ guardian ∧ owedReparation incident person ∧ owedReparation incident guardian := ⟨parties,justice incident person harms.1,justice incident guardian harms.2⟩

theorem isidores_pairing_of_raptus_and_stuprum_can_be_explained_by_intersection_without_identity :
    (∃ x : Aquinas.KindsAndObjectsOfSexualWrong.CaseFeatures, x.forcibleTaking = true ∧ x.guardedStatusViolation = true) ∧
    (∃ x : Aquinas.KindsAndObjectsOfSexualWrong.CaseFeatures, x.forcibleTaking = true ∧ x.guardedStatusViolation = false) :=
  ⟨Aquinas.KindsAndObjectsOfSexualWrong.the_two_historical_categories_overlap_without_being_identical.1,
   Aquinas.KindsAndObjectsOfSexualWrong.the_two_historical_categories_overlap_without_being_identical.2.1⟩

/-- II-II.154.7, arg. 2. The objection reasons from the perpetrator’s sought end to the claim that violence must be irrelevant to moral classification. The object of desire does not decide whether the conduct also includes injustice to another. -/
theorem calling_coercion_incidental_to_a_sought_pleasure_does_not_remove_the_wrong_of_coercion
    {A : Type}
    (seeksPleasure coercive unjust : A → Prop)
    (act : A)
    (purpose : seeksPleasure act)
    (violence : coercive act)
    (injury : ∀ a, coercive a → unjust a) :
    seeksPleasure act ∧ unjust act := ⟨purpose,injury act violence⟩

/-- II-II.154.7, arg. 3. The objection cites the Council of Meaux on a subsequent marriage. A rule against contracting a union need not entail that every union already contracted is legally void. This distinction describes the medieval canon under discussion. -/
theorem an_impediment_to_contracting_a_future_marriage_and_the_status_of_an_existing_union_are_distinct_legal_questions
    {A : Type}
    (prohibitedToContract voidAfterContract : A → Prop)
    (exampleCase : A)
    (restriction : prohibitedToContract exampleCase)
    (existing : ¬ voidAfterContract exampleCase) :
    ¬ (∀ a, prohibitedToContract a → voidAfterContract a) := fun h => existing (h exampleCase restriction)

/-- II-II.154.7, arg. 4. The objection invokes a prior relationship. Aquinas explicitly calls the violence wrongful even in a case he regards as outside a narrower historical penal category. Distinguishing those predicates blocks a general inference of permission. -/
theorem a_preexisting_betrothal_does_not_make_the_infliction_of_violence_innocent
    {A : Type}
    (betrothed coercive wrongful : A → Prop)
    (act : A)
    (bond : betrothed act)
    (force : coercive act)
    (norm : ∀ a, coercive a → wrongful a) :
    betrothed act ∧ wrongful act := ⟨bond,norm act force⟩

/-- II-II.154.7, s. c.. Isidore is cited as condemning the perpetrator’s act. Aquinas’s earlier distinction of who chose what preserves the person harmed from responsibility for what another person imposed without consent. -/
theorem the_contrary_uses_isidores_moral_classification_of_the_act_without_transferring_it_to_the_person_harmed
    {P A : Type}
    (inflictedOn consent choseContraryAct : A → P → Prop)
    (assault : A)
    (person : P)
    (imposed : inflictedOn assault person)
    (freedom : ¬ consent assault person)
    (subject : ∀ a p, choseContraryAct a p → consent a p) :
    inflictedOn assault person ∧ ¬ choseContraryAct assault person := Aquinas.ConsentTheSubjectOfVirtueAndPaulsMetaphorOfFidelityDisputed.an_assault_without_the_persons_consent_cannot_make_the_person_morally_responsible_for_the_assailants_act inflictedOn consent choseContraryAct assault person imposed freedom subject

theorem an_instance_of_raptus_without_stuprum_and_an_instance_of_stuprum_without_raptus_block_identifying_their_extensions :
    (∃ x : Aquinas.KindsAndObjectsOfSexualWrong.CaseFeatures, x.forcibleTaking = true ∧ x.guardedStatusViolation = false) ∧
    (∃ x : Aquinas.KindsAndObjectsOfSexualWrong.CaseFeatures, x.forcibleTaking = false ∧ x.guardedStatusViolation = true) :=
  Aquinas.KindsAndObjectsOfSexualWrong.the_two_historical_categories_overlap_without_being_identical.2

/-- II-II.154.7, ad 2. Aquinas treats violence as relevant to the perpetrator’s choice despite the objection from the final object of desire. The inference concerns the responsibility of the person who wills the violence. -/
theorem an_agents_choice_to_inflict_violence_can_reveal_the_disorder_of_a_deliberately_pursued_end
    {A : Type}
    (choosesViolenceForEnd setsDesireAboveJustice wrongful : A → Prop)
    (act : A)
    (choice : choosesViolenceForEnd act)
    (interpretation : ∀ a, choosesViolenceForEnd a → setsDesireAboveJustice a)
    (justice : ∀ a, setsDesireAboveJustice a → wrongful a) :
    wrongful act := justice act (interpretation act choice)

/-- II-II.154.7, ad 3. Aquinas considers the force, scope and possible repeal of a conciliar provision and distinguishes an impediment to contracting from dissolution after the fact. The selected legal distinction leaves the individual’s consent separate from any parental approval the medieval sources invoke. -/
theorem a_medieval_canonical_obstacle_to_contracting_and_a_judgment_about_the_existing_bond_can_have_different_truth_values
    {A : Type}
    (prohibitedToContract recognizedAfterContract : A → Prop)
    (caseAtIssue : A)
    (restriction : prohibitedToContract caseAtIssue)
    (recognition : recognizedAfterContract caseAtIssue) :
    ¬ (∀ a, prohibitedToContract a → ¬ recognizedAfterContract a) := fun h => h caseAtIssue restriction recognition

/-- II-II.154.7, ad 4. Aquinas quotes an enactment transmitted by Gelasius and distinguishes the narrower old legal charge from wrongful violence. The stated distinction directly defeats the inference that a person otherwise outside that charge may use force. -/
theorem an_exemption_from_a_particular_historical_charge_does_not_excuse_the_use_of_force
    {A : Type}
    (coveredByHistoricalCharge coercive wrongful : A → Prop)
    (incident : A)
    (legalReading : ¬ coveredByHistoricalCharge incident)
    (violence : coercive incident)
    (norm : ∀ a, coercive a → wrongful a) :
    ¬ coveredByHistoricalCharge incident ∧ wrongful incident := ⟨legalReading,norm incident violence⟩

end Aquinas.HistoricalGuardianshipOverlappingLegalTermsAndPersonalConsentDisputed
