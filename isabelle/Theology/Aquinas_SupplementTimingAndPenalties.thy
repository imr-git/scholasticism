theory Aquinas_SupplementTimingAndPenalties
  imports Aquinas_SupplementAttributedCausesAndIntervals
begin

lemma a_rule_protecting_the_innocent_spouse_excludes_dissolution_as_a_penalty_on_the_stated_assumption_of_injury:
  fixes marriage :: "'e"
    and dissolutionInjuresInnocent dissolveAsPenalty :: "'e \<Rightarrow> bool"
  assumes "dissolutionInjuresInnocent marriage"
      "(\<forall> x. dissolutionInjuresInnocent x \<longrightarrow> \<not> dissolveAsPenalty x)"
  shows "\<not> dissolveAsPenalty marriage"
  using assms by blast

lemma the_other_offenses_greater_gravity_determines_the_effect_only_if_impediments_track_gravity:
  fixes spouseRelative ownRelative :: "'e"
    and gravity :: "'e \<Rightarrow> nat"
    and impedes :: "'e \<Rightarrow> bool"
  assumes "gravity spouseRelative < gravity ownRelative"
      "\<not> impedes ownRelative"
      "(\<forall> x y. gravity x < gravity y \<longrightarrow> impedes x \<longrightarrow> impedes y)"
  shows "\<not> impedes spouseRelative"
  using assms by blast

lemma the_later_marriages_survival_excludes_automatic_dissolution_under_a_penal_prohibition:
  fixes laterUnion :: "'e"
    and subjectToPenalty valid :: "'e \<Rightarrow> bool"
  assumes "subjectToPenalty laterUnion \<and> valid laterUnion"
  shows "\<not> ((\<forall> x. subjectToPenalty x \<longrightarrow> \<not> valid x))"
  using assms by blast

lemma the_absence_of_an_independent_name_in_the_mnemonic_is_decisive_only_if_no_impediment_can_be_included_under_another_head:
  fixes ground :: "'e"
    and separatelyListed canInvalidate :: "'e \<Rightarrow> bool"
  assumes "\<not> separatelyListed ground"
      "(\<forall> x. canInvalidate x \<longrightarrow> separatelyListed x)"
  shows "\<not> canInvalidate ground"
  using assms by blast

lemma the_affinity_argument_dissolves_an_apparent_union_when_the_link_precedes_the_marriage_under_review:
  fixes pair :: "'e"
    and earlierAffinity validLaterUnion :: "'e \<Rightarrow> bool"
  assumes "earlierAffinity pair"
      "(\<forall> x. earlierAffinity x \<longrightarrow> \<not> validLaterUnion x)"
  shows "\<not> validLaterUnion pair"
  using assms by blast

lemma the_penal_analogy_requires_a_rule_selecting_loss_of_marriage_as_the_proportionate_consequence:
  fixes offender :: "'e"
    and offendedAgainstMarriage shouldLoseMarriage :: "'e \<Rightarrow> bool"
  assumes "offendedAgainstMarriage offender"
      "(\<forall> x. offendedAgainstMarriage x \<longrightarrow> shouldLoseMarriage x)"
  shows "shouldLoseMarriage offender"
  using assms by blast

datatype affinity_timing_case = BeforeWedding | DuringConsummatedMarriage | AfterDeathUnderPenalty bool
datatype effect_of_affinity_timing = AntecedentObstacle | PriorRightsPreserved | ValidButForbidden | PermittedAfterDispensation
fun assessed_affinity_timing :: "affinity_timing_case \<Rightarrow> effect_of_affinity_timing" where
 "assessed_affinity_timing BeforeWedding = AntecedentObstacle" |
 "assessed_affinity_timing DuringConsummatedMarriage = PriorRightsPreserved" |
 "assessed_affinity_timing (AfterDeathUnderPenalty False) = ValidButForbidden" |
 "assessed_affinity_timing (AfterDeathUnderPenalty True) = PermittedAfterDispensation"
lemma a_prior_affinal_obstacle_a_later_violation_and_a_widowers_penal_restriction_have_different_effects:
 "assessed_affinity_timing BeforeWedding = AntecedentObstacle \<and>
 assessed_affinity_timing DuringConsummatedMarriage = PriorRightsPreserved \<and>
 assessed_affinity_timing (AfterDeathUnderPenalty False) = ValidButForbidden \<and>
 assessed_affinity_timing (AfterDeathUnderPenalty True) = PermittedAfterDispensation"
 by simp

lemma eligibility_for_one_contract_before_twenty_five_refutes_identifying_it_with_full_independent_disposal_of_property:
  fixes person :: "'e"
    and mayMarry mayManageWithoutGuardian :: "'e \<Rightarrow> bool"
  assumes "mayMarry person \<and> \<not> mayManageWithoutGuardian person"
  shows "\<not> ((\<forall> x. mayMarry x \<longrightarrow> mayManageWithoutGuardian x))"
  using assms by blast

lemma the_age_rule_for_religious_profession_transfers_only_if_the_legal_thresholds_of_all_permanent_bonds_agree:
  fixes profession marriage :: "'e"
    and perpetual :: "'e \<Rightarrow> bool"
    and threshold :: "'e \<Rightarrow> nat"
  assumes "perpetual profession \<and> perpetual marriage"
      "threshold profession = 14"
      "(\<forall> x y. perpetual x \<longrightarrow> perpetual y \<longrightarrow> threshold x = threshold y)"
  shows "threshold marriage = 14"
  using assms by metis

lemma shared_need_for_consent_yields_equal_age_rules_only_if_the_historical_law_uses_a_single_presumption_for_both_groups:
  fixes first second :: "'e"
    and requiresConsent :: "'e \<Rightarrow> bool"
    and threshold :: "'e \<Rightarrow> nat"
  assumes "requiresConsent first \<and> requiresConsent second"
      "(\<forall> x y. requiresConsent x \<longrightarrow> requiresConsent y \<longrightarrow> threshold x = threshold y)"
  shows "threshold first = threshold second"
  using assms by blast

lemma knowledge_that_age_is_a_temporary_condition_would_remove_the_bar_only_if_the_only_ground_were_permanent_bodily_incapacity:
  fixes person :: "'e"
    and permanentBodilyImpairment currentlyBarred :: "'e \<Rightarrow> bool"
  assumes "\<not> permanentBodilyImpairment person"
      "(\<forall> x. currentlyBarred x \<longrightarrow> permanentBodilyImpairment x)"
  shows "\<not> currentlyBarred person"
  using assms by blast

lemma a_legal_age_ground_can_be_omitted_by_name_only_if_the_previous_list_allows_no_implicit_members:
  fixes ageCondition :: "'e"
    and expresslyNamed impedes :: "'e \<Rightarrow> bool"
  assumes "\<not> expresslyNamed ageCondition"
      "(\<forall> x. impedes x \<longrightarrow> expresslyNamed x)"
  shows "\<not> impedes ageCondition"
  using assms by blast

lemma a_rule_applied_to_the_usual_case_of_an_age_group_does_not_show_that_every_individual_in_it_has_the_same_capacity:
  fixes representative :: "'e"
    and lacksRelevantCapacity fitsContract :: "'e \<Rightarrow> bool"
  assumes "lacksRelevantCapacity representative"
      "(\<forall> x. lacksRelevantCapacity x \<longrightarrow> \<not> fitsContract x)"
  shows "\<not> fitsContract representative"
  using assms by blast

lemma the_appeal_to_limits_of_natural_growth_supports_a_statutory_age_only_with_an_analogy_between_development_and_legal_capacity:
  fixes development marriage :: "'e"
    and hasDeterminateThreshold :: "'e \<Rightarrow> bool"
  assumes "hasDeterminateThreshold development"
      "hasDeterminateThreshold development \<longrightarrow> hasDeterminateThreshold marriage"
  shows "hasDeterminateThreshold marriage"
  using assms by blast

lemma capacity_for_one_type_of_deliberation_need_not_imply_independent_competence_for_all_economic_contracts:
  fixes person :: "'e"
    and mayGiveMaritalConsent mayManageEstate :: "'e \<Rightarrow> bool"
  assumes "mayGiveMaritalConsent person \<and> \<not> mayManageEstate person"
  shows "((\<exists> x. mayGiveMaritalConsent x \<and> \<not> mayManageEstate x)) \<and> \<not> ((\<forall> x. mayGiveMaritalConsent x \<longrightarrow> mayManageEstate x))"
  using assms by blast

lemma the_same_length_of_two_commitments_does_not_make_their_deliberative_difficulty_equal:
  fixes marriage profession :: "'e"
    and perpetual :: "'e \<Rightarrow> bool"
    and difficulty :: "'e \<Rightarrow> nat"
  assumes "perpetual marriage \<and> perpetual profession"
      "difficulty marriage < difficulty profession"
  shows "\<not> ((\<forall> x y. perpetual x \<longrightarrow> perpetual y \<longrightarrow> difficulty x = difficulty y))"
  using assms by (metis less_irrefl)

lemma the_sources_two_ordinarily_assigned_thresholds_differ_numerically_while_consent_remains_common:
  fixes firstThreshold secondThreshold :: "nat"
  assumes "firstThreshold = 12 \<and> secondThreshold = 14"
  shows "firstThreshold < secondThreshold"
  using assms by arith

lemma absence_of_present_capacity_for_reasoned_consent_is_sufficient_to_block_formation_even_if_the_condition_will_change:
  fixes earlier later :: "'e"
    and sufficientReason validAt :: "'e \<Rightarrow> bool"
  assumes "\<not> sufficientReason earlier \<and> sufficientReason later"
      "(\<forall> t. validAt t \<longrightarrow> sufficientReason t)"
  shows "\<not> validAt earlier \<and> sufficientReason later"
  using assms by blast

lemma the_age_case_is_grouped_with_defective_consent_through_the_authors_claim_about_insufficient_exercise_of_choice:
  fixes party :: "'e"
    and lacksUseOfChoice canGiveConsent valid :: "'e \<Rightarrow> bool"
  assumes "lacksUseOfChoice party"
      "(\<forall> x. lacksUseOfChoice x \<longrightarrow> \<not> canGiveConsent x)"
      "(\<forall> x. valid x \<longrightarrow> canGiveConsent x)"
  shows "\<not> valid party"
  using assms by blast

end
