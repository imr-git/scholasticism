import Scholasticism.Aquinas.SupplementTimingAndPenalties

namespace Aquinas.Supplement

/-- ST Suppl. 59.1. Joseph and Esther as examples (objection 1). -/
theorem the_scriptural_marriages_provide_counterexamples_to_an_unqualified_prohibition_across_all_periods
    (E : Type)
    (joseph esther : E)
    (differentWorship married : E → Prop)
    (josephCase : differentWorship joseph ∧ married joseph)
    (estherCase : differentWorship esther ∧ married esther)
    : (∃ x, differentWorship x ∧ married x) ∧ ¬ (∀ x, differentWorship x → ¬ married x) := ⟨⟨joseph, josephCase⟩, fun h => h esther estherCase.1 estherCase.2⟩

/-- ST Suppl. 59.1. Deuteronomy 21 and the earlier law (objection 2). -/
theorem a_permission_in_deuteronomy_becomes_a_general_permission_in_the_new_law_only_if_unchanging_faith_requires_unchanged_discipline
    (E : Type)
    (old newEra : E)
    (permitsCase : E → Prop)
    (faith : E → Nat)
    (sameFaith : faith old = faith newEra)
    (olderCase : permitsCase old)
    (permanence : ∀ x y, faith x = faith y → permitsCase x → permitsCase y)
    : permitsCase newEra := permanence old newEra sameFaith olderCase

/-- ST Suppl. 59.1. A future conversion attached to a promise (objection 3). -/
theorem validity_of_a_conditional_future_promise_can_establish_present_marriage_only_if_their_time_conditions_agree
    (E : Type)
    (couple : E)
    (conditionalBetrothal presentUnion : E → Prop)
    (promise : conditionalBetrothal couple)
    (transfer : ∀ x, conditionalBetrothal x → presentUnion x)
    : presentUnion couple := transfer couple promise

/-- ST Suppl. 59.1. The natural office and the education of children (objection 4). -/
theorem the_natural_office_of_marriage_would_omit_every_religious_ground_only_if_the_office_had_no_relevant_educational_end
    (E : Type)
    (worshipDifference : E)
    (opposedToNaturalOffice mayBar : E → Prop)
    (noInterference : ¬ opposedToNaturalOffice worshipDifference)
    (soleBasis : ∀ x, mayBar x → opposedToNaturalOffice x)
    : ¬ mayBar worshipDifference := fun h => noInterference (soleBasis worshipDifference h)

/-- ST Suppl. 59.1. A difference of belief between baptized spouses (objection 5). -/
theorem the_baptized_dissenter_case_refutes_a_rule_defined_only_by_difference_inwardly_believed
    (E : Type)
    (couple : E)
    (beliefsDiffer validUnion : E → Prop)
    (caseAtIssue : beliefsDiffer couple ∧ validUnion couple)
    : ¬ (∀ x, beliefsDiffer x → ¬ validUnion x) := fun h => h couple caseAtIssue.1 caseAtIssue.2

/-- ST Suppl. 59.1. The use of light and darkness in 2 Corinthians 6 (contrary argument 1). -/
theorem the_light_and_darkness_argument_requires_applying_pauls_comparison_to_the_marital_partnership
    (E : Type)
    (pair : E)
    (fallsUnderPaulineContrast allowsClosestPartnership validUnion : E → Prop)
    (interpretation : fallsUnderPaulineContrast pair)
    (reading : ∀ x, fallsUnderPaulineContrast x → ¬ allowsClosestPartnership x)
    (maritalPremise : ∀ x, validUnion x → allowsClosestPartnership x)
    : ¬ validUnion pair := fun h => reading pair interpretation (maritalPremise pair h)

/-- ST Suppl. 59.1. The reproach in Malachi 2 (contrary argument 2). -/
theorem the_inference_from_malachis_reproach_to_invalidity_depends_on_excluding_reproach_of_a_valid_but_forbidden_union
    (E : Type)
    (union : E)
    (reproached valid : E → Prop)
    (malachi : reproached union)
    (conclusionRequires : ∀ x, reproached x → ¬ valid x)
    : ¬ valid union := conclusionRequires union malachi

/-- ST Suppl. 59.1. Particular peoples and the historical scope assigned to the law (reply 1). -/
theorem a_permission_for_one_group_under_an_earlier_rule_is_consistent_with_a_prohibition_for_another_group_under_that_rule
    (E : Type)
    (canaan other : E)
    (oldPermission : E → Prop)
    (distinction : ¬ oldPermission canaan ∧ oldPermission other)
    : (∃ group, oldPermission group) ∧ ¬ (∀ group, oldPermission group) := ⟨⟨other, distinction.2⟩, fun h => distinction.1 (h canaan)⟩

/-- ST Suppl. 59.1. Two readings of the Deuteronomic case (reply 2). -/
theorem the_two_proposed_readings_of_the_captive_case_each_supply_a_condition_under_which_the_example_was_allowed
    (E : Type)
    (caseAtIssue : E)
    (permittedNation converts permitted : E → Prop)
    (twoReadings : permittedNation caseAtIssue ∨ converts caseAtIssue)
    (firstRule : ∀ x, permittedNation x → permitted x)
    (secondRule : ∀ x, converts x → permitted x)
    : permitted caseAtIssue := twoReadings.elim (firstRule caseAtIssue) (secondRule caseAtIssue)

/-- ST Suppl. 59.1. The dates of the agreement (reply 3). -/
theorem future_agreement_compatible_with_a_betrothal_does_not_make_the_same_agreement_present_now
    (E : Type)
    (current future : E)
    (worshipAgrees : E → Prop)
    (temporalFacts : ¬ worshipAgrees current ∧ worshipAgrees future)
    : ¬ (worshipAgrees future → worshipAgrees current) := fun h => temporalFacts.1 (h temporalFacts.2)

structure WorshipStatusInArticle where
  baptized : Bool
  professesOrthodoxBelief : Bool
def sameBaptismalStatus (first second : WorshipStatusInArticle) : Bool := first.baptized == second.baptized
def sameInwardProfession (first second : WorshipStatusInArticle) : Bool :=
  first.professesOrthodoxBelief == second.professesOrthodoxBelief
theorem a_baptized_dissenter_and_an_unbaptized_believing_catechumen_receive_different_answers_under_the_historical_disparity_rule :
    let believer : WorshipStatusInArticle := ⟨true, true⟩
    let dissenter : WorshipStatusInArticle := ⟨true, false⟩
    let catechumen : WorshipStatusInArticle := ⟨false, true⟩
    sameBaptismalStatus believer dissenter = true ∧ sameInwardProfession believer dissenter = false ∧
    sameBaptismalStatus believer catechumen = false ∧ sameInwardProfession believer catechumen = true :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- ST Suppl. 59.2. The gateway of the sacraments (objection 1). -/
theorem baptism_as_a_gateway_to_sacraments_excludes_all_marriage_only_if_every_true_marriage_must_be_received_as_a_sacrament
    (E : Type)
    (couple : E)
    (baptized receivesSacrament trueMarriage : E → Prop)
    (unbaptized : ¬ baptized couple)
    (sacramentalRule : ∀ x, receivesSacrament x → baptized x)
    (exclusiveDefinition : ∀ x, trueMarriage x → receivesSacrament x)
    : ¬ trueMarriage couple := fun h => unbaptized (sacramentalRule couple (exclusiveDefinition couple h))

/-- ST Suppl. 59.2. The objection’s counting argument (objection 2). -/
theorem a_count_of_two_would_strengthen_an_obstacle_only_if_disparity_increased_with_the_number_of_unbaptized_parties
    (one two : Nat)
    (bars : Nat → Prop)
    (comparison : one < two)
    (oneCase : bars one)
    (monotone : ∀ i j, i < j → bars i → bars j)
    : bars two := monotone one two comparison oneCase

/-- ST Suppl. 59.2. A gentile and a Jewish person (objection 3). -/
theorem different_rites_between_two_unbaptized_partners_are_a_bar_only_under_the_legal_framework_to_which_they_are_subject
    (E : Type)
    (couple : E)
    (differingRites invalid : E → Prop)
    (difference : differingRites couple)
    (indiscriminateRule : ∀ x, differingRites x → invalid x)
    : invalid couple := indiscriminateRule couple difference

/-- ST Suppl. 59.2. The scope of the virtue named by Augustine (objection 4). -/
theorem a_requirement_of_chastity_in_the_full_theological_sense_would_exclude_natural_marriage_only_if_that_perfection_were_essential_to_it
    (E : Type)
    (union : E)
    (perfectChastity trueMarriage : E → Prop)
    (readingOfAugustine : ¬ perfectChastity union)
    (premise : ∀ x, trueMarriage x → perfectChastity x)
    : ¬ trueMarriage union := fun h => readingOfAugustine (premise union h)

/-- ST Suppl. 59.2. A gloss on Romans 14 (objection 5). -/
theorem reading_the_gloss_as_condemning_every_single_act_would_conflict_with_the_exculpating_case_proposed_for_true_marriage
    (E : Type)
    (act : E)
    (sinful withinTrueMarriage : E → Prop)
    (glossAsRead : sinful act)
    (objectionPremise : ∀ x, withinTrueMarriage x → ¬ sinful x)
    : ¬ withinTrueMarriage act := fun h => objectionPremise act h glossAsRead

/-- ST Suppl. 59.2. The word wife in 1 Corinthians 7 (contrary argument 1). -/
theorem pauls_use_of_wife_provides_a_case_of_an_existing_marriage_once_the_temporal_setting_of_conversion_is_supplied
    (E : Type)
    (woman : E)
    (calledWife existingMarriage : E → Prop)
    (paulineLanguage : calledWife woman)
    (title : ∀ x, calledWife x → existingMarriage x)
    : existingMarriage woman := title woman paulineLanguage

/-- ST Suppl. 59.2. A later perfection and an earlier office (contrary argument 2). -/
theorem a_prior_natural_office_can_be_present_without_the_additional_perfection_of_grace
    (E : Type)
    (couple : E)
    (naturalOffice perfectionOfGrace : E → Prop)
    (naturalCase : naturalOffice couple)
    (graceAbsent : ¬ perfectionOfGrace couple)
    : (∃ x, naturalOffice x ∧ ¬ perfectionOfGrace x) ∧ ¬ (∀ x, naturalOffice x → perfectionOfGrace x) := ⟨⟨couple, naturalCase, graceAbsent⟩, fun h => graceAbsent (h couple naturalCase)⟩

/-- ST Suppl. 59.2. Natural office and habitual signification (reply 1). -/
theorem actual_ecclesial_celebration_is_not_required_for_the_natural_office_that_the_source_attributes_to_the_unbaptized_couple
    (E : Type)
    (couple : E)
    (naturalOffice actualSacramentalReception existingMarriage : E → Prop)
    (situation : naturalOffice couple ∧ ¬ actualSacramentalReception couple)
    (validityInThatRespect : ∀ x, naturalOffice x → existingMarriage x)
    : existingMarriage couple ∧ ¬ actualSacramentalReception couple := ⟨validityInThatRespect couple situation.1, situation.2⟩

/-- ST Suppl. 59.2. Two parties and a relational opposition (reply 2). -/
theorem two_baptismal_statuses_can_differ_when_only_one_party_is_outside_and_agree_when_both_are_outside
    (first second : Bool)
    (oneOutside : first = false)
    (otherOutside : second = false)
    : first = second ∧ first ≠ true := ⟨oneOutside.trans otherOutside.symm, fun h => by simp [oneOutside] at h⟩

/-- ST Suppl. 59.2. Which law binds the parties? (reply 3). -/
theorem a_local_positive_rule_can_distinguish_a_mixed_rite_pair_from_an_all_licensed_case_without_invoking_ecclesiastical_jurisdiction
    (E : Type)
    (couple : E)
    (forbiddenLocally churchHasJurisdiction excludedByLocalLaw : E → Prop)
    (positiveRule : forbiddenLocally couple)
    (jurisdiction : ¬ churchHasJurisdiction couple)
    (appliesLocally : ∀ x, forbiddenLocally x → excludedByLocalLaw x)
    : excludedByLocalLaw couple ∧ ¬ churchHasJurisdiction couple := ⟨appliesLocally couple positiveRule, jurisdiction⟩

/-- ST Suppl. 59.2. The sense of true in the virtue claim (reply 4). -/
theorem virtue_named_from_attainment_of_its_final_end_is_a_stronger_predicate_than_the_presence_of_its_particular_operation
    (E : Type)
    (act : E)
    (hasParticularOperation attainsFinalEnd virtueInFullSense : E → Prop)
    (caseAtIssue : hasParticularOperation act ∧ ¬ attainsFinalEnd act)
    (fullSense : ∀ x, virtueInFullSense x → attainsFinalEnd x)
    : hasParticularOperation act ∧ ¬ virtueInFullSense act := ⟨caseAtIssue.1, fun h => caseAtIssue.2 (fullSense act h)⟩

/-- ST Suppl. 59.2. A judgment on a life and on each action (reply 5). -/
theorem a_particular_just_and_temperate_act_refutes_the_distributive_reading_that_every_act_of_the_person_is_sinful
    (E : Type)
    (maritalAct : E)
    (orderedToJusticeAndTemperance sinful : E → Prop)
    (asToIntention : orderedToJusticeAndTemperance maritalAct)
    (judgment : ∀ x, orderedToJusticeAndTemperance x → ¬ sinful x)
    : ¬ (∀ x, sinful x) := fun h => judgment maritalAct asToIntention (h maritalAct)

end Aquinas.Supplement
