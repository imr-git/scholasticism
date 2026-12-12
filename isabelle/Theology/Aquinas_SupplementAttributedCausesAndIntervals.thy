theory Aquinas_SupplementAttributedCausesAndIntervals
  imports Aquinas_SupplementCapacityAndEvidence
begin

lemma inability_to_stop_ordinary_bodily_actions_blocks_the_disputed_case_only_if_the_permission_to_interfere_is_uniform:
  fixes walking maritalAct :: "'e"
    and couldPrevent :: "'e \<Rightarrow> bool"
  assumes "\<not> couldPrevent walking"
      "couldPrevent maritalAct \<longrightarrow> couldPrevent walking"
  shows "\<not> couldPrevent maritalAct"
  using assms by blast

lemma a_ranking_of_powers_excludes_interference_only_if_the_higher_power_never_permits_it:
  fixes higher lower :: "'e"
    and strength :: "'e \<Rightarrow> nat"
    and canImpede :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "strength lower < strength higher"
      "(\<forall> x y. strength x < strength y \<longrightarrow> \<not> canImpede x y)"
  shows "\<not> canImpede lower higher"
  using assms by blast

lemma if_every_alleged_case_has_an_available_remedy_it_cannot_supply_a_permanent_impediment:
  fixes caseAtIssue :: "'e"
    and remediable permanent diriment :: "'e \<Rightarrow> bool"
  assumes "remediable caseAtIssue"
      "(\<forall> x. permanent x \<longrightarrow> \<not> remediable x)"
      "(\<forall> x. diriment x \<longrightarrow> permanent x)"
  shows "\<not> diriment caseAtIssue"
  using assms by blast

lemma a_uniform_underlying_capacity_requires_a_partner_independent_effect_only_if_no_other_input_matters:
  fixes first second :: "'e"
    and underlyingCapacity :: "'e \<Rightarrow> nat"
    and effect :: "'e \<Rightarrow> bool"
  assumes "underlyingCapacity first = underlyingCapacity second"
      "(\<forall> x y. underlyingCapacity x = underlyingCapacity y \<longrightarrow> (effect x \<longleftrightarrow> effect y))"
  shows "effect first \<longleftrightarrow> effect second"
  using assms by blast

lemma the_decretal_cited_in_the_contrary_conditions_permission_to_separate_on_inability_to_remedy_the_case:
  fixes situation :: "'e"
    and allegedImpediment remediable maySeparate :: "'e \<Rightarrow> bool"
  assumes "allegedImpediment situation \<and> \<not> remediable situation"
      "(\<forall> x. allegedImpediment x \<longrightarrow> \<not> remediable x \<longrightarrow> maySeparate x)"
  shows "maySeparate situation"
  using assms by blast

lemma the_argument_from_job_and_the_human_example_requires_a_transfer_from_superior_power_to_the_same_kind_of_effect:
  fixes human allegedAgent :: "'e"
    and strength :: "'e \<Rightarrow> nat"
    and couldCauseInability :: "'e \<Rightarrow> bool"
  assumes "strength human < strength allegedAgent"
      "couldCauseInability human"
      "(\<forall> x y. strength x < strength y \<longrightarrow> couldCauseInability x \<longrightarrow> couldCauseInability y)"
  shows "couldCauseInability allegedAgent"
  using assms by blast

lemma a_partner_specific_impediment_does_not_justify_the_unrestricted_remarriage_bar_of_the_intrinsic_case:
 assumes "\<not> canPerformWith firstPartner" "canPerformWith otherPartner"
 shows "firstPartner \<noteq> otherPartner \<and> \<not> (\<forall>p. \<not> canPerformWith p)"
 using assms by auto

lemma selective_permission_in_the_historical_explanation_does_not_entail_permission_to_interfere_with_every_bodily_act:
  fixes generative ordinary :: "'e"
    and especiallyPermitted :: "'e \<Rightarrow> bool"
  assumes "especiallyPermitted generative \<and> \<not> especiallyPermitted ordinary"
  shows "\<not> ((\<forall> x. especiallyPermitted x))"
  using assms by blast

lemma permission_for_an_interference_is_consistent_with_the_permitting_agents_superior_power:
  fixes divine subordinate :: "'e"
    and power :: "'e \<Rightarrow> nat"
    and permitsInterferenceBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "power subordinate < power divine"
      "permitsInterferenceBy divine subordinate"
  shows "permitsInterferenceBy divine subordinate \<and> \<not> power divine < power subordinate"
  using assms by auto

lemma the_existence_of_a_hypothetical_remedy_does_not_make_a_case_remediable_by_permitted_human_means:
  fixes r :: "'e"
    and conceivable permittedHuman succeeds :: "'e \<Rightarrow> bool"
  assumes "conceivable r"
      "(\<forall> x. succeeds x \<longrightarrow> \<not> permittedHuman x)"
  shows "((\<exists> x. conceivable x)) \<and> \<not> ((\<exists> x. succeeds x \<and> permittedHuman x))"
  using assms by blast

lemma a_selective_cause_in_the_authors_model_can_differ_by_partner_without_a_difference_in_the_general_capacity:
  fixes first second :: "'e"
    and underlyingCapacity :: "'e \<Rightarrow> nat"
    and selectivelyAffected :: "'e \<Rightarrow> bool"
  assumes "underlyingCapacity first = underlyingCapacity second"
      "selectivelyAffected first \<and> \<not> selectivelyAffected second"
  shows "\<not> ((\<forall> x y. underlyingCapacity x = underlyingCapacity y \<longrightarrow> (selectivelyAffected x \<longleftrightarrow> selectivelyAffected y)))"
  using assms by blast

lemma eligibility_for_baptism_transfers_to_marriage_only_if_consent_has_the_same_causal_place_in_both:
  fixes individual :: "'e"
    and mayReceiveBaptism mayContractMarriage :: "'e \<Rightarrow> bool"
  assumes "mayReceiveBaptism individual"
      "(\<forall> x. mayReceiveBaptism x \<longrightarrow> mayContractMarriage x)"
  shows "mayContractMarriage individual"
  using assms by blast

lemma bodily_capacity_excludes_every_impediment_only_if_the_intellectual_capacity_for_consent_is_irrelevant:
  fixes party :: "'e"
    and canPerformBodilyAct noImpediment :: "'e \<Rightarrow> bool"
  assumes "canPerformBodilyAct party"
      "(\<forall> x. canPerformBodilyAct x \<longrightarrow> noImpediment x)"
  shows "noImpediment party"
  using assms by blast

lemma the_inference_from_uncertain_permanence_requires_permanence_to_be_necessary_even_for_defects_of_consent_at_the_time_of_contract:
  fixes caseAtIssue :: "'e"
    and knownPermanent canJudgeInvalid :: "'e \<Rightarrow> bool"
  assumes "\<not> knownPermanent caseAtIssue"
      "(\<forall> x. canJudgeInvalid x \<longrightarrow> knownPermanent x)"
  shows "\<not> canJudgeInvalid caseAtIssue"
  using assms by blast

lemma omission_of_a_name_from_a_mnemonic_excludes_a_ground_only_if_every_ground_is_named_individually:
  fixes ground :: "'e"
    and namedSeparately excludesMarriage :: "'e \<Rightarrow> bool"
  assumes "\<not> namedSeparately ground"
      "(\<forall> x. excludesMarriage x \<longrightarrow> namedSeparately x)"
  shows "\<not> excludesMarriage ground"
  using assms by blast

lemma a_more_radical_loss_of_rational_consent_is_a_ground_if_that_loss_is_the_explanation_in_the_error_case:
  fixes error absence :: "'e"
    and impairment :: "'e \<Rightarrow> nat"
    and preventsConsent :: "'e \<Rightarrow> bool"
  assumes "impairment error < impairment absence"
      "preventsConsent error"
      "(\<forall> x y. impairment x < impairment y \<longrightarrow> preventsConsent x \<longrightarrow> preventsConsent y)"
  shows "preventsConsent absence"
  using assms by blast

lemma a_person_unable_to_give_the_particular_contractual_consent_cannot_form_a_marriage_by_that_consent:
  fixes person :: "'e"
    and canGiveConsent formsMarriage :: "'e \<Rightarrow> bool"
  assumes "\<not> canGiveConsent person"
      "(\<forall> x. formsMarriage x \<longrightarrow> canGiveConsent x)"
  shows "\<not> formsMarriage person"
  using assms by blast

definition consent_possible_at_contract :: "(nat \<Rightarrow> bool) \<Rightarrow> nat \<Rightarrow> bool" where
 "consent_possible_at_contract useAt contractDate \<longleftrightarrow> useAt contractDate"
lemma the_pertinent_time_for_the_exercise_of_reason_is_the_formation_of_the_contract:
 assumes "useAt lucid" "\<not> useAt interrupted"
 shows "consent_possible_at_contract useAt lucid \<and> \<not> consent_possible_at_contract useAt interrupted \<and> lucid \<noteq> interrupted"
 using assms unfolding consent_possible_at_contract_def by auto

lemma the_same_absence_of_personal_consent_can_be_irrelevant_to_one_rites_immediate_cause_and_decisive_for_the_other:
  fixes baptism marriage :: "'e"
    and requiresConsentAsCause canOccurWithoutIt :: "'e \<Rightarrow> bool"
  assumes "\<not> requiresConsentAsCause baptism \<and> canOccurWithoutIt baptism"
      "requiresConsentAsCause marriage"
      "(\<forall> x. requiresConsentAsCause x \<longrightarrow> \<not> canOccurWithoutIt x)"
  shows "canOccurWithoutIt baptism \<and> \<not> canOccurWithoutIt marriage"
  using assms by blast

lemma performance_can_remain_possible_when_the_consent_required_for_marriage_is_absent:
  fixes party :: "'e"
    and bodilyAble hasConsent validContract :: "'e \<Rightarrow> bool"
  assumes "bodilyAble party \<and> \<not> hasConsent party"
      "(\<forall> x. validContract x \<longrightarrow> hasConsent x)"
  shows "bodilyAble party \<and> \<not> validContract party"
  using assms by blast

lemma recovering_the_ability_to_consent_at_a_later_time_does_not_supply_consent_to_an_earlier_contract:
  fixes first later :: "'e"
    and useOfReason validContract :: "'e \<Rightarrow> bool"
  assumes "\<not> useOfReason first \<and> useOfReason later"
      "(\<forall> t. validContract t \<longrightarrow> useOfReason t)"
  shows "\<not> validContract first \<and> useOfReason later"
  using assms by blast

lemma a_specific_absence_of_rational_consent_can_be_included_under_a_general_intellectual_defect_without_being_named_separately:
  fixes caseAtIssue :: "'e"
    and lacksReason intellectualGround lacksValidConsent :: "'e \<Rightarrow> bool"
  assumes "lacksReason caseAtIssue"
      "(\<forall> x. lacksReason x \<longrightarrow> intellectualGround x)"
      "(\<forall> x. intellectualGround x \<longrightarrow> lacksValidConsent x)"
  shows "intellectualGround caseAtIssue \<and> lacksValidConsent caseAtIssue"
  using assms by blast

end
