import Scholasticism.Aquinas.MoralHumanLegislation
import Scholasticism.Aquinas.CommonMoralPrinciplesExceptionalCasesAndRenewalOfJudgment

namespace Aquinas.PracticalJudgmentTheMakingOfStatutesAndTheirClassification

/-- I-II.95.1, arg. 1. The objection commends willing action following admonition. The argument that laws are unnecessary requires that private admonition be sufficient for the whole audience. -/
theorem the_superiority_of_voluntary_formation_makes_legal_discipline_redundant_only_if_advice_reaches_everyone_who_needs_formation
    {P : Type}
    (learner : P)
    (needsFormation adviceSuffices needsLaw : P → Prop)
    (need : needsFormation learner)
    (universalReach : ∀ p, needsFormation p → adviceSuffices p)
    (substitution : ∀ p, adviceSuffices p → ¬ needsLaw p) :
    ¬ needsLaw learner := substitution learner (universalReach learner need)

/-- I-II.95.1, ad 1. Aquinas distinguishes dispositions. The previous analysis of legal discipline explains why repeated initial compliance can prepare an otherwise resistant person for voluntary virtue. Preparation is weaker than an assurance of perfected virtue. -/
theorem the_success_of_admonition_with_a_well_disposed_learner_does_not_establish_its_sufficiency_for_a_recalcitrant_learner
    {P : Type}
    (willing resistant : P)
    (adviceSuffices initiallyRestrained repeated prepared : P → Prop)
    (advice : adviceSuffices willing)
    (recalcitrance : ¬ adviceSuffices resistant)
    (discipline : initiallyRestrained resistant)
    (practice : ∀ p, initiallyRestrained p → repeated p)
    (formation : ∀ p, repeated p → prepared p) :
    (adviceSuffices willing ∧ ¬ adviceSuffices resistant) ∧ prepared resistant ∧ willing ≠ resistant := by
  have later := Aquinas.MoralHumanLegislation.discipline_of_law_can_prepare_voluntary_habit initiallyRestrained repeated prepared resistant discipline practice formation
  exact ⟨⟨advice,recalcitrance⟩,later,fun e => recalcitrance (e ▸ advice)⟩

/-- I-II.95.1, arg. 2. Ethics V supplies the description of the just judge. The objection transfers excellence of living justice to a preference for unrestricted discretion in every actual case. -/
theorem the_description_of_a_judge_as_living_justice_does_not_by_itself_establish_that_every_actual_judge_exceeds_a_general_rule
    {J : Type}
    (judge : J)
    (livingJustice enablesDiscretion : J → Prop)
    (ideal : livingJustice judge)
    (priority : ∀ j, livingJustice j → enablesDiscretion j) :
    enablesDiscretion judge := priority judge ideal

/-- I-II.95.1, ad 2. The three comparisons from Rhetoric I address the number of wise agents needed, advance deliberation, and the effect of passions about present parties. A general rule can reduce each demand while leaving particular factfinding to the judge. -/
theorem scarcity_of_wise_judges_pressure_of_time_and_a_personal_stake_give_separate_reasons_to_settle_general_matters_in_advance
    {M : Type}
    (caseJudgment generalRule : M)
    (requiresManyWise limitedTime vulnerableToBias : M → Prop)
    (situations : requiresManyWise caseJudgment ∧ limitedTime caseJudgment ∧ vulnerableToBias caseJudgment)
    (legislature : ¬ requiresManyWise generalRule ∧ ¬ limitedTime generalRule ∧ ¬ vulnerableToBias generalRule) :
    (∃ m, requiresManyWise m ∧ limitedTime m ∧ vulnerableToBias m) ∧ (∃ m, ¬ requiresManyWise m ∧ ¬ limitedTime m ∧ ¬ vulnerableToBias m) ∧ caseJudgment ≠ generalRule := ⟨⟨caseJudgment,situations⟩,⟨generalRule,legislature⟩,fun e => legislature.1 (e ▸ situations.1)⟩

/-- I-II.95.1, arg. 3. The objector requires attention to each individual act and assigns such attention to a wise judge. The proposed choice between wisdom and legislation assumes a general law must already determine each singular fact. -/
theorem the_singularity_of_actions_defeats_general_legislation_only_if_a_rule_must_itself_decide_every_future_question_of_fact
    {C : Type}
    (future : C)
    (decidableInAdvance : C → Prop)
    (generalLawSuffices : Prop)
    (contingency : ¬ decidableInAdvance future)
    (exhaustive : generalLawSuffices → ∀ c, decidableInAdvance c) :
    ¬ generalLawSuffices := fun g => contingency (exhaustive g future)

/-- I-II.95.1, ad 3. Aquinas gives the existence of the deed as his example of what must be left to judges. Combining an ascertained fact with a general conditional illustrates the complementarity of judicial and legislative work. -/
theorem a_general_rule_can_supply_the_norm_while_the_judge_determines_whether_its_condition_has_occurred
    {C : Type}
    (dispute : C)
    (established happened consequenceDue : C → Prop)
    (finding : established dispute)
    (judgmentOfFact : ∀ c, established c → happened c)
    (generalNorm : ∀ c, happened c → consequenceDue c) :
    happened dispute ∧ consequenceDue dispute := by
  have h := judgmentOfFact dispute finding
  exact ⟨h,generalNorm dispute h⟩

/-- I-II.95.1, s. c.. Isidore gives protection of the innocent and restraint of wrongdoing as reasons for law. The immediate public effect can concern a person other than the one whose behavior is restrained. -/
theorem isidores_protection_of_the_innocent_supplies_a_public_reason_for_law_even_before_the_recalcitrant_have_become_virtuous
    {P : Type}
    (citizen offender : P)
    (safeguarded improved : P → Prop)
    (restrained : P → Prop)
    (restraint : restrained offender)
    (publicEffect : ∀ p, restrained p → safeguarded citizen)
    (initial : ¬ improved offender) :
    safeguarded citizen ∧ ¬ improved offender := ⟨publicEffect offender restraint,initial⟩

/-- I-II.95.2, arg. 1. The objection from Aristotle contrasts what was originally indifferent with the binding differentiated content. It assumes derivation must uniquely select the option before the legislator acts. -/
theorem initial_indifference_between_two_legal_choices_excludes_natural_derivation_if_derivation_always_selects_a_unique_option
    {S : Type}
    (first second : S)
    (permissible : S → Prop)
    (derived : Prop)
    (initial : permissible first ∧ permissible second)
    (alternatives : first ≠ second)
    (unique : derived → ∀ x y, permissible x → permissible y → x = y) :
    ¬ derived := fun h => alternatives (unique h first second initial.1 initial.2)

/-- I-II.95.2, ad 1. Aquinas assigns the legal indifference to derivation by determination. Reusing the central counterexample gives two admissible options and one chosen one, sufficient to distinguish permission by nature from legal selection. -/
theorem determination_can_give_a_selected_option_legal_force_when_the_natural_requirement_also_allowed_an_alternative
    {S : Type}
    (first second : S)
    (admissible selected binding : S → Prop)
    (options : admissible first ∧ admissible second)
    (decision : selected first ∧ ¬ selected second)
    (enactment : ∀ s, binding s ↔ selected s) :
    (first ≠ second ∧ ¬ (∀ s, admissible s → selected s)) ∧ binding first ∧ ¬ binding second := by
  have choice := Aquinas.MoralHumanLegislation.a_general_requirement_can_leave_several_determinations_open admissible selected first second options decision
  exact ⟨choice,(enactment first).2 decision.1,fun h => decision.2 ((enactment second).1 h)⟩

/-- I-II.95.2, arg. 2. The objection distinguishes positive law from the class of conclusions already belonging to nature. It assumes every possible relationship to the natural law is deduction as a conclusion. -/
theorem distinguishing_positive_from_natural_law_excludes_their_derivation_relation_only_if_every_derivative_is_a_natural_conclusion
    {N : Type}
    (statute : N)
    (derived conclusion natural : N → Prop)
    (positiveAlone : ¬ natural statute)
    (modes : ∀ n, derived n → conclusion n)
    (naturalReason : ∀ n, conclusion n → natural n) :
    ¬ derived statute := fun h => positiveAlone (naturalReason statute (modes statute h))

/-- I-II.95.2, ad 2. The response restricts the objector’s premise to conclusions. A choice from admissible options provides a counterexample to the proposed exhaustion of all forms of derivation. -/
theorem a_positive_determination_can_derive_its_range_of_options_from_the_natural_rule_without_itself_being_a_deduction_from_that_rule
    {N : Type}
    (statute : N)
    (determination derived deduced : N → Prop)
    (selection : determination statute)
    (specifications : ∀ n, determination n → derived n)
    (underdetermined : ¬ deduced statute) :
    (derived statute ∧ ¬ deduced statute) ∧ ¬ (∀ n, derived n → deduced n) := by
  have h := specifications statute selection
  exact ⟨⟨h,underdetermined⟩,fun all => underdetermined (all statute h)⟩

/-- I-II.95.2, arg. 3. The reasoning assumes identical natural principles would always result in identical civil rules. -/
theorem divergent_positive_laws_exclude_derivation_from_one_natural_source_if_each_source_admits_only_one_determination
    {P N : Type}
    (first second : P)
    (lawFor : P → N)
    (derivedFromSameSource : Prop)
    (diversity : lawFor first ≠ lawFor second)
    (unique : derivedFromSameSource → lawFor first = lawFor second) :
    ¬ derivedFromSameSource := fun h => diversity (unique h)

/-- I-II.95.2, ad 3. The reply assigns diversity to the circumstances of application. The one criterion qualifies both selections, while distinguishing the objects selected. -/
theorem different_civil_determinations_can_fit_different_conditions_under_one_common_requirement
    {C S : Type}
    (first second : C)
    (optionFor : C → S)
    (fits : C → S → Prop)
    (conditions : fits first (optionFor first) ∧ fits second (optionFor second))
    (difference : optionFor first ≠ optionFor second) :
    (∃ s, fits first s) ∧ (∃ s, fits second s) ∧ first ≠ second := ⟨⟨optionFor first,conditions.1⟩,⟨optionFor second,conditions.2⟩,fun e => difference (congrArg optionFor e)⟩

/-- I-II.95.2, arg. 4. The jurist denies that reasons can be given for all measures of the ancestors. The objection treats a giveable reason as required by every derivation. -/
theorem julians_observation_that_some_inherited_enactments_lack_a_giveable_reason_tests_the_assumption_that_every_derivation_is_demonstrable
    {N : Type}
    (inherited : N)
    (derived reasonCanBeGiven : N → Prop)
    (julian : ¬ reasonCanBeGiven inherited)
    (demand : ∀ n, derived n → reasonCanBeGiven n) :
    ¬ derived inherited := fun h => julian (demand inherited h)

/-- I-II.95.2, ad 4. Aquinas applies the jurist’s observation to determinations. Ethics VI supplies practical experts whose perception of the fitting choice can be credited without reducing it to demonstrative deduction. -/
theorem the_experienced_judgment_which_selects_a_fitting_detail_can_be_reasonable_without_a_demonstration_that_it_is_the_only_fitting_choice
    {S : Type}
    (option : S)
    (judgedFitting reasonable demonstrativelyUnique : S → Prop)
    (experienced : judgedFitting option)
    (practicalWarrant : ∀ s, judgedFitting s → reasonable s)
    (contingent : ¬ demonstrativelyUnique option) :
    (reasonable option ∧ ¬ demonstrativelyUnique option) ∧ ¬ (∀ s, reasonable s → demonstrativelyUnique s) := by
  have h := practicalWarrant option experienced
  exact ⟨⟨h,contingent⟩,fun all => contingent (all option h)⟩

/-- I-II.95.2, s. c.. Cicero describes things having their beginning in nature, receiving customary approval and becoming sanctioned in law. The sequence exhibits compatibility of natural source and positive recognition. -/
theorem ciceros_sequence_from_nature_through_custom_to_statute_makes_a_positive_sanction_compatible_with_a_natural_origin
    {N : Type}
    (norm : N)
    (natural customary sanctioned : N → Prop)
    (origin : natural norm)
    (reception : customary norm)
    (cicero : ∀ n, natural n → customary n → sanctioned n) :
    (natural norm ∧ sanctioned norm) ∧ ¬ (∀ n, sanctioned n → ¬ natural n) := by
  have h := cicero norm origin reception
  exact ⟨⟨origin,h⟩,fun all => all norm h origin⟩

/-- I-II.95.3, arg. 1. The objector compares Isidore’s three general criteria with a list of more specific qualities. The inference to redundancy assumes that subordination to a prior criterion leaves no explanatory use for additional conditions. -/
theorem a_shorter_list_of_principles_makes_a_longer_list_redundant_only_if_clarifying_the_applications_adds_no_content
    {Q : Type}
    (clarity : Q)
    (fallsUnderEarlier redundant : Q → Prop)
    (commonHeading : fallsUnderEarlier clarity)
    (objection : ∀ q, fallsUnderEarlier q → redundant q) :
    redundant clarity := objection clarity commonHeading

/-- I-II.95.3, arg. 2. Cicero describes justice within the honorable. The objector transfers that inclusion to superfluity of naming justice separately. The response assigns its own disciplinary office. -/
theorem the_inclusion_of_justice_in_honestum_would_exclude_an_independent_reason_for_listing_it_only_if_every_named_part_were_redundant
    {Q : Type}
    (justice honorable : Q)
    (partOf : Q → Q → Prop)
    (redundant : Q → Prop)
    (cicero : partOf justice honorable)
    (premise : ∀ q, partOf q honorable → redundant q) :
    redundant justice := premise justice cicero

/-- I-II.95.3, arg. 3. The objection takes Isidore’s distinction of custom and written law as reason that consistency with local custom cannot be a condition of law. -/
theorem distinguishing_a_written_law_from_custom_excludes_conformity_to_custom_only_if_conformity_requires_identity
    {X : Type}
    (law custom : X)
    (agrees : X → X → Prop)
    (distinct : law ≠ custom)
    (identityRequired : ∀ x y, agrees x y → x = y) :
    ¬ agrees law custom := fun h => distinct (identityRequired law custom h)

/-- I-II.95.3, arg. 4. The objector rules out absolute necessity in a matter for human judgment and equates the remaining necessity relative to an end with utility. Its result concerns the extension of its chosen predicates. -/
theorem identifying_every_requirement_for_an_end_with_utility_leaves_no_distinct_task_for_necessity_in_the_list
    {Q : Type}
    (legalNecessary absolute towardEnd useful : Q → Prop)
    (options : ∀ q, legalNecessary q → absolute q ∨ towardEnd q)
    (discretion : ∀ q, legalNecessary q → ¬ absolute q)
    (reduction : ∀ q, towardEnd q → useful q) :
    ∀ q, legalNecessary q → useful q := fun q h => (options q h).elim (fun a => (discretion q h a).elim) (reduction q)

/-- I-II.95.3, co.. Aquinas relates the general headings to religion, discipline, and public benefit. Within the third he distinguishes averting harm, obtaining good and clarity protecting against misinterpretation. The earlier welfare deduction supplies this last branch. -/
theorem the_detailed_requirements_of_law_distinguish_respect_for_divine_good_the_capacity_of_subjects_and_their_common_welfare
    {N : Type}
    (rule : N)
    (fittingReligion withinCapacity avoidsHarm obtainsGood clear publicWelfare : N → Prop)
    (divineMeasure : fittingReligion rule)
    (naturalMeasure : withinCapacity rule)
    (civicConditions : avoidsHarm rule ∧ obtainsGood rule ∧ clear rule)
    (endOfLaw : ∀ n, avoidsHarm n → obtainsGood n → clear n → publicWelfare n) :
    (fittingReligion rule ∧ withinCapacity rule) ∧ publicWelfare rule := ⟨⟨divineMeasure,naturalMeasure⟩,Aquinas.MoralHumanLegislation.legislative_qualities_follow_the_end_of_law avoidsHarm obtainsGood clear publicWelfare rule civicConditions endOfLaw⟩

/-- I-II.95.4, arg. 1. The objector compares near universal use with Isidore’s description of natural right as common to all. A transfer from prevalence to the class natural is needed. -/
theorem the_widespread_use_of_the_law_of_nations_does_not_distinguish_it_from_what_is_natural_if_the_classification_uses_geographical_extent_alone
    {N : Type}
    (practice : N)
    (widespread natural : N → Prop)
    (usage : widespread practice)
    (criterion : ∀ n, widespread n → natural n) :
    natural practice := criterion practice usage

/-- I-II.95.4, ad 1. Aquinas calls the law of nations natural in a respect, since reason readily derives it from common principles. He distinguishes what is proper to rational society from what organisms share by nature. -/
theorem a_common_conclusion_of_human_reason_can_belong_to_the_law_of_nations_without_being_an_inclination_shared_by_all_animals
    {N : Type}
    (exchange : N)
    (easilyDerived commonlyAccepted sharedWithAnimals : N → Prop)
    (rational : easilyDerived exchange)
    (agreement : ∀ n, easilyDerived n → commonlyAccepted n)
    (scope : ¬ sharedWithAnimals exchange) :
    (commonlyAccepted exchange ∧ ¬ sharedWithAnimals exchange) ∧ ¬ (∀ n, commonlyAccepted n → sharedWithAnimals n) := by
  have h := agreement exchange rational
  exact ⟨⟨h,scope⟩,fun all => scope (all exchange h)⟩

/-- I-II.95.4, arg. 2. The objection starts from equal force in otherwise differently named enactments. The inference to mere material difference presupposes that equal force exhausts the formal classification. -/
theorem equal_binding_force_does_not_distinguish_statutes_and_plebiscites_if_force_is_the_only_formal_ground_for_the_division
    {N K F : Type}
    (statute plebiscite : N)
    (force : N → F)
    (kind : N → K)
    (parity : force statute = force plebiscite)
    (exhaustive : ∀ x y, force x = force y → kind x = kind y) :
    kind statute = kind plebiscite := exhaustive statute plebiscite parity

/-- I-II.95.4, arg. 3. The objection accepts the existence of further occupations in a city and presupposes that every distinct occupation must receive a special legal classification. -/
theorem enumerating_a_rule_for_every_office_would_require_a_special_legal_division_for_an_office_outside_isidores_list
    {O : Type}
    (otherOffice : O)
    (occupation namedDivision : O → Prop)
    (existence : occupation otherOffice)
    (unlisted : ¬ namedDivision otherOffice) :
    ¬ (∀ office, occupation office → namedDivision office) := fun all => unlisted (all otherOffice existence)

/-- I-II.95.4, arg. 4. The objection notes that the name of a legislator is accidental to the law. If the classification depended on the personal name alone it would lack the basis required of an essential division. -/
theorem a_division_by_the_identity_of_a_legislator_alone_would_fail_the_requirement_of_an_intrinsic_basis
    {D : Type}
    (personalName : D)
    (accidental intrinsic : D → Prop)
    (identityOfMaker : accidental personalName)
    (perSe : ∀ d, intrinsic d → ¬ accidental d) :
    ¬ intrinsic personalName := fun h => perSe personalName h identityOfMaker

/-- I-II.95.4, co.. The central answer supplies several independent grounds of division, including derivation, service of the common good, public authority and material object directed. Its matter-based distinction gives a counterexample to classifying statutes solely by force. -/
theorem legal_force_can_remain_equal_across_two_enactments_whose_sources_or_subject_matters_give_them_different_kinds
    {N A K F : Type}
    (first second : N)
    (matter : N → A)
    (kind : N → K)
    (force : N → F)
    (subjects : matter first ≠ matter second)
    (criterion : ∀ a b, kind a = kind b → matter a = matter b)
    (equalForce : force first = force second) :
    (force first = force second ∧ kind first ≠ kind second) ∧ ¬ (∀ x y, force x = force y → kind x = kind y) := by
  have kinds := Aquinas.MoralHumanLegislation.a_statute_can_be_divided_by_its_matter_despite_its_name matter kind first second subjects criterion
  exact ⟨⟨equalForce,kinds⟩,fun all => kinds (all first second equalForce)⟩

end Aquinas.PracticalJudgmentTheMakingOfStatutesAndTheirClassification
