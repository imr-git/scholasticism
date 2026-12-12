import Scholasticism.Aquinas.ComparingStatesPersonsAndTheParablesThreeYieldsDisputed

namespace Aquinas.TheScopesOfANameAndTheDifferenceBetweenSensibleIntensityAndFaultDisputed

/-- II-II.153.1, arg. 1. The objector notices language applicable to food and riches. If a case falls under the broader use without belonging to the principal matter, it establishes unequal extensions rather than the absence of a principal use. -/
theorem augustines_language_of_satiety_and_abundance_in_the_confessions_gives_a_broader_use_of_the_term
    {G : Type}
    (broad principal : G → Prop)
    (plenty : G)
    (witness : broad plenty ∧ ¬ principal plenty) :
    ¬ (∀ g, broad g ↔ principal g) := Aquinas.FormsOfCivicAndHouseholdPrudenceDisputed.retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain broad principal plenty witness

/-- II-II.153.1, arg. 2. Proverbs 20 applies a term to wine. The objection needs every such predication to identify the substance named as the vice’s immediate object. A term also applied because of a causal association defeats that inference. -/
theorem the_proverb_about_wine_identifies_the_principal_matter_only_if_its_predication_is_direct
    {G : Type}
    (named principal : G → Prop)
    (wine : G)
    (proverb : named wine)
    (consequentUse : ¬ principal wine) :
    ¬ (∀ g, named g → principal g) := fun h => consequentUse (h wine proverb)

/-- II-II.153.1, arg. 3. The objector reasons from other objects of an eager appetite. One instance of the word outside its principal use proves that the extensions are unequal while leaving the special use open. -/
theorem a_general_use_of_libido_in_multiple_matters_can_coexist_with_a_principal_use_in_one
    {G : Type}
    (broad strict : G → Prop)
    (other : G)
    (facts : broad other ∧ ¬ strict other) :
    ¬ (∀ g, broad g ↔ strict g) := Aquinas.FormsOfCivicAndHouseholdPrudenceDisputed.retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain broad strict other facts

/-- II-II.153.1, s. c.. The contrary adduces Augustine’s application of Paul’s image of sowing and reaping. A passage applied to a case within the principal matter witnesses this use without making every Pauline use of flesh univocal. -/
theorem augustines_application_of_sowing_in_the_flesh_supplies_an_instance_of_the_specific_use
    {T G : Type}
    (applies : T → G → Prop)
    (properMatter : G → Prop)
    (paulineImage : T)
    (caseAtIssue : G)
    (reading : applies paulineImage caseAtIssue)
    (augustine : properMatter caseAtIssue) :
    ∃ g, applies paulineImage g ∧ properMatter g := ⟨caseAtIssue,reading,augustine⟩

/-- II-II.153.1, ad 1. Aquinas admits a secondary use for excess in any matter. His restriction of the principal sense depends on his assessment of which pleasures can most strongly absorb appetite and on his account of how a name is especially applied. -/
theorem the_glosss_broad_reading_of_excess_in_galatians_five_preserves_a_primary_use_by_analogy_with_temperance
    {A : Type}
    (absorbs loosens specialMatter : A → Prop)
    (pleasure : A)
    (intensity : absorbs pleasure)
    (effect : ∀ a, absorbs a → loosens a)
    (naming : ∀ a, loosens a → specialMatter a) :
    specialMatter pleasure := Aquinas.DesireAndMoralOrder.the_restricted_sense_of_lust_depends_on_the_intensity_of_its_proper_pleasure absorbs loosens specialMatter pleasure intensity effect naming

/-- II-II.153.1, ad 2. Aquinas allows either a use by extension to abundance or an attribution through a possible effect of excess wine. A disjunction of interpretations yields the common linguistic attribution, without proving that either explanation is the only one. -/
theorem aquinas_offers_two_reasons_for_the_wording_of_proverbs_either_excess_or_an_associated_occasion
    {G : Type}
    (excessive incentive described : G → Prop)
    (wine : G)
    (alternatives : excessive wine ∨ incentive wine)
    (broadUse : ∀ g, excessive g → described g)
    (causalUse : ∀ g, incentive g → described g) :
    described wine := alternatives.elim (broadUse wine) (causalUse wine)

/-- II-II.153.1, ad 3. The reply distinguishes a name borne especially by a particular class from its occurrence in other matters. An instance of each kind shows both inclusion and a broader extension. -/
theorem augustines_special_use_of_libido_can_name_a_case_within_the_more_general_use_of_appetite
    {G : Type}
    (strict broadlyDesiring : G → Prop)
    (primary other : G)
    (specific : strict primary)
    (extension : ∀ g, strict g → broadlyDesiring g)
    (otherUse : broadlyDesiring other ∧ ¬ strict other) :
    (strict primary ∧ broadlyDesiring primary) ∧ ¬ (∀ g, broadlyDesiring g → strict g) := ⟨⟨specific,extension primary specific⟩,fun h => otherUse.2 (h other otherUse.1)⟩

/-- II-II.153.2, arg. 1. The objection invokes Augustine’s Soliloquies and treats impediments to perfection as exclusions of virtue. A lesser but good act prevents that move unless common virtue and its greatest attainment are identified. -/
theorem an_interruption_to_one_form_of_excellence_is_insufficient_to_show_the_loss_of_virtue_in_general
    {A : Type}
    (good occupiesTimeForOtherGood : A → Prop)
    (act : A)
    (status : good act)
    (opportunity : occupiesTimeForOtherGood act) :
    ¬ (∀ a, occupiesTimeForOtherGood a → ¬ good a) := fun h => h act opportunity status

/-- II-II.153.2, arg. 2. Aristotle and Jerome are cited on the interruption of thought or prophetic activity. Aquinas’s comparison with rationally chosen sleep supplies a counterexample to the assumed universal link from interruption to fault. -/
theorem temporarily_paused_intellectual_activity_need_not_be_a_failure_of_rational_choice
    {A : Type}
    (interruptsReflection disordered : A → Prop)
    (sleep : A)
    (pause : interruptsReflection sleep)
    (rational : ¬ disordered sleep) :
    ¬ (∀ a, interruptsReflection a → disordered a) := fun h => rational (h sleep pause)

/-- II-II.153.2, arg. 3. The objection draws on Augustine’s account of original sin. A consequence attributed to an inherited condition establishes a personally sinful act only given a further rule linking the two kinds of attribution. -/
theorem the_argument_from_original_sin_requires_a_bridge_from_inherited_condition_to_personal_choice
    {A : Type}
    (involvesInheritedCondition personallyGuilty : A → Prop)
    (act : A)
    (condition : involvesInheritedCondition act)
    (contrary : ¬ personallyGuilty act) :
    ¬ (∀ a, involvesInheritedCondition a → personallyGuilty a) := fun h => contrary (h act condition)

/-- II-II.153.2, s. c.. Augustine is cited regarding what he judges compatible with nature, custom and precept in the patriarchs’ circumstances. The selected deduction makes due circumstances and fitting end express assumptions of the author’s general rule. -/
theorem augustines_appeal_to_the_patriarchs_offers_a_counterinstance_to_universal_condemnation
    {A : Type}
    (fittingEnd due disordered : A → Prop)
    (act : A)
    (endOfAct : fittingEnd act)
    (context : due act)
    (rule : ∀ a, fittingEnd a → due a → ¬ disordered a) :
    ¬ disordered act := Aquinas.DesireAndMoralOrder.sexual_activity_can_be_well_ordered_in_the_authors_teleology fittingEnd due disordered act endOfAct context rule

/-- II-II.153.2, ad 1. Aquinas distinguishes what impedes virtue as such from what occupies time that could be given to something he regards as higher. Augustine’s interpretation of Martha and Mary illustrates praise of one good and preference for another. -/
theorem augustines_comparison_of_martha_and_mary_preserves_the_goodness_of_the_less_preferred_work
    {A : Type}
    (good : A → Prop)
    (preferred : A → A → Prop)
    (martha mary : A)
    (service : good martha)
    (comparison : preferred mary martha) :
    ¬ (∀ x y, preferred x y → ¬ good y) := fun h => h mary martha comparison service

/-- II-II.153.2, ad 2. Aquinas expressly repeats the distinction between quantity and the rational mean. The strength of sensory pleasure and a temporary interruption in contemplation do not decide the order of the choice. -/
theorem the_strength_of_sensible_pleasure_is_compatible_with_rational_measure_under_the_authors_stated_conditions
    {A : Type}
    (intense fitsReason mean : A → Prop)
    (act : A)
    (quantity : intense act)
    (intention : fitsReason act)
    (measure : ∀ a, fitsReason a → mean a) :
    intense act ∧ mean act := Aquinas.EnduringPurposeAndTheDistributionOfDutiesDisputed.an_extreme_description_by_quantity_can_be_consonant_with_the_rational_mean_in_the_circumstances intense fitsReason mean act quantity intention measure

/-- II-II.153.2, ad 3. Aquinas reads Augustine as distinguishing a transmitted penal condition from a personal act imputed to a regenerate parent. With a fitting end and due circumstances the normative rule rules out the latter even as the former is affirmed on these historical theological premises. -/
theorem augustine_distinguishes_a_condition_stemming_from_the_first_sin_from_imputing_a_present_personal_sin
    {A : Type}
    (penal fitting due personalFault : A → Prop)
    (act : A)
    (augustine : penal act)
    (orientation : fitting act)
    (circumstances : due act)
    (account : ∀ a, fitting a → due a → ¬ personalFault a) :
    penal act ∧ ¬ personalFault act := ⟨augustine,Aquinas.DesireAndMoralOrder.sexual_activity_can_be_well_ordered_in_the_authors_teleology fitting due personalFault act orientation circumstances account⟩

end Aquinas.TheScopesOfANameAndTheDifferenceBetweenSensibleIntensityAndFaultDisputed
