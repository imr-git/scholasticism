import Scholasticism.Aquinas.SacrilegeAndThePremisesOfAquinasTeleologicalRankingDisputed

namespace Aquinas.TwoSensesOfContinenceAndTheWordingOfAmbrosesObjectionDisputed

/-- II-II.155.1, arg. 1. Aristotle places continence alongside virtue. Aquinas understands the division as concerning perfection of disposition and allows that resistance to an unruly appetite is praiseworthy under the wider description. -/
theorem a_separate_place_in_aristotles_division_excludes_full_virtue_only_in_the_respect_that_defines_the_division
    {A : Type}
    (resists praiseworthy fullyOrdered : A → Prop)
    (struggle : A)
    (resistance : resists struggle)
    (praise : ∀ a, resists a → praiseworthy a)
    (division : ¬ fullyOrdered struggle) :
    ∃ a, praiseworthy a ∧ ¬ fullyOrdered a := Aquinas.ContinenceAndWill.self_command_can_be_praiseworthy_while_unruly_desire_remains resists praiseworthy fullyOrdered struggle resistance praise division

/-- II-II.155.1, arg. 2. The objection invokes Augustine on the impossibility of misusing virtue. Refusal of a good act is restraint in the generic sense but lacks conformity with right reason. The two senses have different extensions. -/
theorem resisting_a_good_desire_exposes_the_difference_between_holding_back_and_virtuous_self_command
    {A : Type}
    (holdsBack rightReason properContinence : A → Prop)
    (refusal : A)
    (resists : holdsBack refusal)
    (refusesGood : ¬ rightReason refusal)
    (standard : ∀ a, properContinence a → rightReason a) :
    holdsBack refusal ∧ ¬ properContinence refusal := ⟨resists,fun h => refusesGood (standard refusal h)⟩

/-- II-II.155.1, arg. 3. The objection assumes that virtue restrains a person only from the unlawful. Aquinas’s earlier distinction between precept and a counsel for a higher end allows a renunciation without a general prohibition. -/
theorem the_galatian_gloss_on_refraining_from_lawful_goods_does_not_imply_a_duty_on_everyone_to_refuse_them
    {A : Type}
    (helps required counsel : A → Prop)
    (renunciation : A)
    (endOfAct : helps renunciation)
    (freedom : ¬ required renunciation)
    (ruleOfCounsel : ∀ a, helps a → ¬ required a → counsel a) :
    counsel renunciation ∧ ¬ required renunciation := Aquinas.AnOccasionOfScandalAnOptionalCounselAndTheDemandsOfPublicOfficeDisputed.a_renunciation_that_removes_an_impediment_to_perfection_can_be_a_counsel_without_a_universal_prohibition helps required counsel renunciation endOfAct freedom ruleOfCounsel

/-- II-II.155.1, s. c.. The contrary quotes Andronicus on a habit undefeated by pleasure. The wider account of virtue follows from the praiseworthiness of such resistance, even with a contrary attraction still present. -/
theorem andronicuss_unconquered_habit_can_be_praiseworthy_without_settling_whether_all_appetite_is_ordered
    {A : Type}
    (holdsFirm praiseworthy fullyOrdered : A → Prop)
    (caseAtIssue : A)
    (andronicus : holdsFirm caseAtIssue)
    (value : ∀ a, holdsFirm a → praiseworthy a)
    (attraction : ¬ fullyOrdered caseAtIssue) :
    ∃ a, praiseworthy a ∧ ¬ fullyOrdered a := Aquinas.ContinenceAndWill.self_command_can_be_praiseworthy_while_unruly_desire_remains holdsFirm praiseworthy fullyOrdered caseAtIssue andronicus value attraction

/-- II-II.155.1, ad 1. The reply specifically identifies the respect in which continence falls short. A person can choose well while their appetite remains out of order. The fuller virtue includes good order of appetite. -/
theorem aristotles_distinction_marks_what_resistance_lacks_in_comparison_with_full_moral_virtue
    {A : Type}
    (choosesRight orderedAppetite fullyTemperate : A → Prop)
    (struggle : A)
    (choice : choosesRight struggle)
    (appetite : ¬ orderedAppetite struggle)
    (completeness : ∀ a, fullyTemperate a → orderedAppetite a) :
    ∃ a, choosesRight a ∧ ¬ fullyTemperate a := Aquinas.ContinenceAndWill.temperance_adds_an_ordering_of_appetite_to_the_good_choice choosesRight orderedAppetite fullyTemperate struggle choice appetite completeness

/-- II-II.155.1, ad 2. Aquinas distinguishes persisting in a true rational measure from holding stubbornly to distorted judgment. Two cases of holding firm with opposed relations to right reason refute identification of the two states. -/
theorem steadfastness_can_describe_both_continence_and_obstinacy_while_their_rational_standards_differ
    {A : Type}
    (persists followsRightReason : A → Prop)
    (continent obstinate : A)
    (both : persists continent ∧ persists obstinate)
    (distinct : followsRightReason continent ∧ ¬ followsRightReason obstinate) :
    ¬ (∀ a b, persists a → persists b → (followsRightReason a ↔ followsRightReason b)) := fun h => distinct.2 ((h continent obstinate both.1 both.2).1 distinct.1)

/-- II-II.155.1, ad 3. Aquinas returns the gloss to the first sense of continence. In that sense II–II.152 applies to a freely chosen dedication for contemplation, on the hierarchy of ends Aquinas assumes. -/
theorem the_glosss_renunciation_of_a_lawful_lesser_good_uses_the_sense_of_contemplative_dedication
    {A : Type}
    (forContemplation orderedToHigherGood praiseworthy : A → Prop)
    (dedication : A)
    (purpose : forContemplation dedication)
    (higher : ∀ a, forContemplation a → orderedToHigherGood a)
    (standard : ∀ a, orderedToHigherGood a → praiseworthy a) :
    praiseworthy dedication := Aquinas.VirginityAndPurpose.setting_aside_a_lesser_good_can_be_ordered_to_the_good_of_contemplation forContemplation orderedToHigherGood praiseworthy dedication purpose higher standard

/-- II-II.155.2, arg. 1. The Summa’s objection reads continentem, while a searchable Latin edition of Ambrose’s De officiis reads concinentem in the same sentence. Harmony in all conduct supplies no universal technical use of continence without a further semantic premise. The formal distinction records this consequence of the variant. -/
theorem the_objection_from_ambrose_needs_a_lexical_step_from_general_harmony_to_the_technical_virtue_of_continence
    {A : Type}
    (harmonious concernsTechnicalContinence : A → Prop)
    (action : A)
    (generalDecorum : harmonious action)
    (differentMatter : ¬ concernsTechnicalContinence action) :
    ¬ (∀ a, harmonious a → concernsTechnicalContinence a) := fun h => differentMatter (h action generalDecorum)

/-- II-II.155.2, arg. 2. The objection invokes fear and Seneca’s comparison of anger with madness. Aquinas distinguishes the pressure to flee a good and the attraction of a pleasure. A forceful fear alone does not fall under the proposed strict office of restraint. -/
theorem the_intensity_of_fear_or_anger_does_not_determine_the_direction_in_which_a_passion_moves
    {A : Type}
    (withdraws attracts strictMatter : A → Prop)
    (fear : A)
    (withdrawal : withdraws fear)
    (direction : ¬ attracts fear)
    (measure : ∀ a, strictMatter a → attracts a) :
    ∃ a, withdraws a ∧ ¬ strictMatter a := Aquinas.ContinenceAndWill.restraint_properly_concerns_a_passion_moving_toward_an_object withdraws attracts strictMatter fear withdrawal direction measure

/-- II-II.155.2, arg. 3. The objection uses 1 Timothy’s language about desire for money to interpret Cicero. A genuine use for nonfinancial desire defeats the claim that the financial use fixes every occurrence. -/
theorem ciceros_cupiditas_points_exclusively_to_gain_only_if_the_word_has_the_financial_sense_throughout
    {A : Type}
    (calledCupidity financial : A → Prop)
    (other : A)
    (caseAtIssue : calledCupidity other ∧ ¬ financial other) :
    ¬ (∀ a, calledCupidity a ↔ financial a) := Aquinas.FormsOfCivicAndHouseholdPrudenceDisputed.retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain calledCupidity financial other caseAtIssue

/-- II-II.155.2, arg. 4. The objection argues from customary speech about sexual continence to an exclusion of appetite for food. More frequent use need not exhaust the domain of cases in Aristotle’s description. -/
theorem customary_frequency_of_a_word_in_one_context_is_insufficient_to_exclude_the_use_in_another
    {A : Type}
    (inDomain especiallyNamed : A → Prop)
    (food : A)
    (domain : inDomain food)
    (lessCommon : ¬ especiallyNamed food) :
    ¬ (∀ a, inDomain a → especiallyNamed a) := fun h => lessCommon (h food domain)

/-- II-II.155.2, arg. 5. The objection points to cases Aristotle treats as outside ordinary natural appetites. Even if a case involves touch, that does not meet every condition of the author’s strict technical use. -/
theorem a_restriction_to_ordinary_human_appetites_requires_more_than_a_classification_by_sensory_modality
    {A : Type}
    (tactile withinStrictMatter : A → Prop)
    (exceptional : A)
    (sense : tactile exceptional)
    (restriction : ¬ withinStrictMatter exceptional) :
    ¬ (∀ a, tactile a → withinStrictMatter a) := fun h => restriction (h exceptional sense)

/-- II-II.155.2, s. c.. The contrary assigns continence and temperance the same proper matter. The derivation about preservation in q.141 supplies an instance involving touch, to which the identification of their matter may apply. -/
theorem aristotles_comparison_with_temperance_uses_the_earlier_identification_of_a_central_bodily_matter
    {A : Type}
    (preserves leadingPleasure tactile : A → Prop)
    (food : A)
    (need : preserves food)
    (purpose : ∀ a, preserves a → leadingPleasure a)
    (sensory : ∀ a, leadingPleasure a → tactile a) :
    tactile food := Aquinas.TemperanceAndMeasure.pleasures_attending_preservation_identify_temperances_principal_sensory_matter preserves leadingPleasure tactile food need purpose sensory

/-- II-II.155.2, ad 1. Aquinas interprets the Ambrose text available to him as using continence more broadly, by analogy with temperance. A case admitting rational restraint without belonging to the strict matter distinguishes the extensions. -/
theorem the_extended_use_of_restraint_allows_a_broader_field_than_the_strict_matter_of_continence
    {A : Type}
    (broad strict : A → Prop)
    (other : A)
    (facts : broad other ∧ ¬ strict other) :
    ¬ (∀ a, broad a ↔ strict a) := Aquinas.FormsOfCivicAndHouseholdPrudenceDisputed.retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain broad strict other facts

/-- II-II.155.2, ad 2. Aquinas explains fear by its tendency to withdraw and anger by its pursuit of a perceived injury. The wider label of restraint can be attached to the latter without equating these two directions of passion. -/
theorem fear_calls_for_steadiness_in_pursuit_while_anger_can_be_restrained_in_a_qualified_sense
    {A : Type}
    (withdraws pursues : A → Prop)
    (fear anger : A)
    (fearCase : withdraws fear ∧ ¬ pursues fear)
    (angerCase : pursues anger) :
    withdraws fear ∧ pursues anger ∧ fear ≠ anger := ⟨fearCase.1,angerCase,fun h => fearCase.2 (h ▸ angerCase)⟩

/-- II-II.155.2, ad 3. Aquinas offers two readings of Cicero. His reply requires that each proposed interpretation make the quotation compatible with the technical thesis, without selecting one as lexically certain. -/
theorem either_the_wider_use_of_continence_or_the_narrower_use_of_desire_can_accommodate_ciceros_language
    {I : Type}
    (broadContinence strictAppetite fitsText : I → Prop)
    (reading : I)
    (alternatives : broadContinence reading ∨ strictAppetite reading)
    (first : ∀ i, broadContinence i → fitsText i)
    (second : ∀ i, strictAppetite i → fitsText i) :
    fitsText reading := alternatives.elim (first reading) (second reading)

/-- II-II.155.2, ad 4. Aquinas appeals to what he regards as different intensity to explain customary speech. Explicit acknowledgment of both cases distinguishes the customary emphasis from Aristotle’s wider technical domain. -/
theorem more_frequent_application_to_sexual_desire_leaves_the_food_case_in_the_aristotelian_domain
    {G : Type}
    (properMatter moreFrequentlyNamed : G → Prop)
    (food sex : G)
    (aristotle : properMatter food ∧ properMatter sex)
    (usage : ¬ moreFrequentlyNamed food ∧ moreFrequentlyNamed sex) :
    properMatter food ∧ properMatter sex ∧ ¬ (∀ g, properMatter g → moreFrequentlyNamed g) := ⟨aristotle.1,aristotle.2,fun h => usage.1 (h food aristotle.1)⟩

/-- II-II.155.2, ad 5. Aquinas restricts unqualified continence to appetites he calls connatural. Ethical responsibility for doing harm is a different question. This result concerns the restricted vocabulary and what its historical classification presupposes. -/
theorem qualified_resistance_can_be_described_where_the_aristotelian_definition_of_unqualified_continence_does_not_apply
    {A : Type}
    (resisted connatural strictCase : A → Prop)
    (exceptional : A)
    (resistance : resisted exceptional)
    (classification : ¬ connatural exceptional)
    (scope : ∀ a, strictCase a → connatural a) :
    resisted exceptional ∧ ¬ strictCase exceptional := ⟨resistance,fun h => classification (scope exceptional h)⟩

end Aquinas.TwoSensesOfContinenceAndTheWordingOfAmbrosesObjectionDisputed
