theory Aquinas_SupplementClassesOfImpediments
  imports Aquinas_SupplementIntentionAndMaritalGoods
begin

lemma the_absence_of_named_impediments_elsewhere_transfers_to_marriage_only_if_the_sacraments_have_the_same_constitutive_requirements:
  fixes marriage otherRite :: "'e"
    and namedImpediments :: "'e \<Rightarrow> bool"
  assumes "\<not> namedImpediments otherRite"
      "namedImpediments marriage \<longrightarrow> namedImpediments otherRite"
  shows "\<not> namedImpediments marriage"
  using assms by blast

lemma a_lower_rank_of_perfection_bounds_the_number_of_impediments_only_under_the_assumed_monotonicity_rule:
  fixes marriage otherRite :: "'e"
    and perfection impedimentCount :: "'e \<Rightarrow> nat"
  assumes "perfection marriage \<le> perfection otherRite"
      "(\<forall> x y. perfection x \<le> perfection y \<longrightarrow> impedimentCount x \<le> impedimentCount y)"
  shows "impedimentCount marriage \<le> impedimentCount otherRite"
  using assms by blast

lemma a_universal_need_for_a_remedy_would_exclude_all_ineligible_persons_only_if_this_remedy_were_uniquely_available:
  fixes bearsWound eligibleForMarriage :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. bearsWound x)"
      "(\<forall> x. bearsWound x \<longrightarrow> eligibleForMarriage x)"
  shows "(\<forall> x. eligibleForMarriage x)"
  using assms by blast

lemma variation_in_prohibited_degrees_eliminates_all_legal_grounds_only_on_an_exhaustive_and_rigid_account_of_law:
  fixes degree :: "'e"
    and varies groundedNaturally groundedPositively legitimateRule :: "'e \<Rightarrow> bool"
  assumes "varies degree"
      "(\<forall> x. varies x \<longrightarrow> \<not> groundedNaturally x)"
      "\<not> groundedPositively degree"
      "(\<forall> x. legitimateRule x \<longrightarrow> groundedNaturally x \<or> groundedPositively x)"
  shows "\<not> legitimateRule degree"
  using assms by blast

lemma opposition_between_a_predicate_and_its_negation_at_a_fixed_case_excludes_a_middle_only_for_that_same_case:
  fixes caseAtIssue :: "'e"
    and allowed :: "'e \<Rightarrow> bool"
  assumes "allowed caseAtIssue \<or> \<not> allowed caseAtIssue"
  shows "\<not> (\<not> allowed caseAtIssue \<and> \<not> \<not> allowed caseAtIssue)"
  using assms by blast

lemma a_prohibition_against_contracting_would_require_dissolution_only_if_every_prohibited_mode_prevented_a_true_bond:
  fixes union :: "'e"
    and prohibited trueBond mustDissolve :: "'e \<Rightarrow> bool"
  assumes "prohibited union"
      "(\<forall> x. prohibited x \<longrightarrow> \<not> trueBond x)"
      "(\<forall> x. \<not> trueBond x \<longrightarrow> mustDissolve x)"
  shows "mustDissolve union"
  using assms by blast

lemma indivisibility_excludes_dissolution_of_a_true_bond_but_does_not_by_itself_show_that_every_apparent_contract_was_true:
  fixes caseAtIssue :: "'e"
    and trueMarriage divisible :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. trueMarriage x \<longrightarrow> \<not> divisible x)"
      "trueMarriage caseAtIssue"
  shows "\<not> divisible caseAtIssue"
  using assms by blast

lemma unbounded_variety_of_accidental_defects_implies_unbounded_essential_types_only_if_accidental_defects_must_all_be_essential:
  fixes accidental essential :: "'e \<Rightarrow> bool"
    and manyAccidents :: "('e \<Rightarrow> bool) \<Rightarrow> bool"
  assumes "manyAccidents accidental"
      "(\<forall> x. accidental x \<longrightarrow> essential x)"
      "(\<forall> p q. ((\<forall> x. p x \<longrightarrow> q x)) \<longrightarrow> manyAccidents p \<longrightarrow> manyAccidents q)"
  shows "manyAccidents essential"
  using assms by blast

lemma distinct_particular_circumstances_force_distinct_types_only_if_classification_is_injective:
  fixes first second :: "'e"
    and kind :: "'e \<Rightarrow> 'f"
  assumes "first \<noteq> second"
      "(\<forall> x y. kind x = kind y \<longrightarrow> x = y)"
  shows "kind first \<noteq> kind second"
  using assms by blast

datatype historical_marital_impediment = ImpedEcclesialProhibition | ImpedRestrictedSeason | ImpedError | ImpedCoercion | ImpedIncapacityToConsummate | ImpedServileCondition | ImpedHolyOrders | ImpedVow | ImpedPriorMarriage | ImpedDisparityOfWorship | ImpedKinship | ImpedAffinity | ImpedPublicHonesty | ImpedPriorAdulterousCrime
datatype marital_impediment_ground = ImpedGroundSolemnity | ImpedGroundDefectOfConsent | ImpedGroundPersonalCapacity | ImpedGroundPriorContinence | ImpedGroundOtherSpouse | ImpedGroundDisproportion | ImpedGroundDirectKinship | ImpedGroundRelationThroughMarriage | ImpedGroundRelationThroughBetrothal | ImpedGroundPriorWrongfulRelation
fun ground_of_marital_impediment :: "historical_marital_impediment \<Rightarrow> marital_impediment_ground" where
  "ground_of_marital_impediment ImpedEcclesialProhibition = ImpedGroundSolemnity" |
  "ground_of_marital_impediment ImpedRestrictedSeason = ImpedGroundSolemnity" |
  "ground_of_marital_impediment ImpedError = ImpedGroundDefectOfConsent" |
  "ground_of_marital_impediment ImpedCoercion = ImpedGroundDefectOfConsent" |
  "ground_of_marital_impediment ImpedIncapacityToConsummate = ImpedGroundPersonalCapacity" |
  "ground_of_marital_impediment ImpedServileCondition = ImpedGroundPersonalCapacity" |
  "ground_of_marital_impediment ImpedHolyOrders = ImpedGroundPriorContinence" |
  "ground_of_marital_impediment ImpedVow = ImpedGroundPriorContinence" |
  "ground_of_marital_impediment ImpedPriorMarriage = ImpedGroundOtherSpouse" |
  "ground_of_marital_impediment ImpedDisparityOfWorship = ImpedGroundDisproportion" |
  "ground_of_marital_impediment ImpedKinship = ImpedGroundDirectKinship" |
  "ground_of_marital_impediment ImpedAffinity = ImpedGroundRelationThroughMarriage" |
  "ground_of_marital_impediment ImpedPublicHonesty = ImpedGroundRelationThroughBetrothal" |
  "ground_of_marital_impediment ImpedPriorAdulterousCrime = ImpedGroundPriorWrongfulRelation"

lemma precisely_two_of_the_fourteen_named_obstacles_are_solemnity_only_and_two_operate_through_consent:
  "(ground_of_marital_impediment i = ImpedGroundSolemnity \<longleftrightarrow> i = ImpedEcclesialProhibition \<or> i = ImpedRestrictedSeason) \<and>
   (ground_of_marital_impediment i = ImpedGroundDefectOfConsent \<longleftrightarrow> i = ImpedError \<or> i = ImpedCoercion) \<and>
   (ground_of_marital_impediment i = ImpedGroundPriorContinence \<longleftrightarrow> i = ImpedHolyOrders \<or> i = ImpedVow)"
  by (cases i) simp_all

lemma a_two_person_contract_has_party_specific_failure_cases_even_when_a_single_persons_conditions_are_satisfied:
  fixes first second :: "'e"
    and qualifiedParty :: "'e \<Rightarrow> bool"
    and bilateral :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "qualifiedParty first \<and> \<not> qualifiedParty second"
      "(\<forall> x y. bilateral x y \<longrightarrow> qualifiedParty x \<and> qualifiedParty y)"
  shows "qualifiedParty first \<and> \<not> bilateral first second"
  using assms by blast

lemma an_ordering_by_number_of_prerequisites_can_go_in_the_opposite_direction_to_an_ordering_by_perfection:
  fixes marriage comparator :: "'e"
    and perfection requirements :: "'e \<Rightarrow> nat"
  assumes "perfection marriage < perfection comparator"
      "requirements comparator < requirements marriage"
  shows "\<not> ((\<forall> x y. perfection x < perfection y \<longrightarrow> requirements x \<le> requirements y))"
  using assms by fastforce

lemma the_availability_of_another_remedy_undercuts_universal_eligibility_for_this_one:
  fixes person :: "'e"
    and otherRemedy :: "'f"
    and needsRemedy eligibleForMarriage :: "'e \<Rightarrow> bool"
    and adequate :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "needsRemedy person \<and> \<not> eligibleForMarriage person"
      "adequate otherRemedy person"
  shows "((\<exists> x. needsRemedy x \<and> \<not> eligibleForMarriage x \<and> (\<exists> r. adequate r x))) \<and> \<not> ((\<forall> x. needsRemedy x \<longrightarrow> eligibleForMarriage x))"
  using assms by blast

lemma natural_divine_and_civil_law_can_each_supply_a_ground_under_an_aspect_of_the_institution:
  fixes naturalLaw divineLaw civilLaw :: "'e"
    and governsNature governsSacrament governsCommunity maySpecify :: "'e \<Rightarrow> bool"
  assumes "governsNature naturalLaw \<and> governsSacrament divineLaw \<and> governsCommunity civilLaw"
      "(\<forall> x. governsNature x \<or> governsSacrament x \<or> governsCommunity x \<longrightarrow> maySpecify x)"
  shows "maySpecify naturalLaw \<and> maySpecify divineLaw \<and> maySpecify civilLaw"
  using assms by blast

lemma eligibility_with_one_person_and_ineligibility_with_another_lie_between_the_two_universal_extremes:
  fixes permittedPartner excludedPartner :: "'e"
    and eligibleWith :: "'e \<Rightarrow> bool"
  assumes "eligibleWith permittedPartner \<and> \<not> eligibleWith excludedPartner"
  shows "\<not> ((\<forall> p. eligibleWith p)) \<and> \<not> ((\<forall> p. \<not> eligibleWith p))"
  using assms by blast

lemma an_omitted_required_solemnity_can_be_culpable_while_the_sacrament_stands:
  fixes celebration :: "'e"
    and omitsDiscipline allEssentials atFault valid :: "'e \<Rightarrow> bool"
  assumes "omitsDiscipline celebration \<and> allEssentials celebration"
      "(\<forall> x. omitsDiscipline x \<longrightarrow> atFault x)"
      "(\<forall> x. allEssentials x \<longrightarrow> valid x)"
  shows "atFault celebration \<and> valid celebration"
  using assms by blast

lemma a_ground_present_at_formation_and_a_later_obstacle_have_different_consequences_for_a_true_bond:
  fixes attempted actual :: "'e"
    and defectAtFormation laterObstacle trueBond :: "'e \<Rightarrow> bool"
  assumes "defectAtFormation attempted"
      "laterObstacle actual \<and> trueBond actual"
      "(\<forall> x. defectAtFormation x \<longrightarrow> \<not> trueBond x)"
  shows "\<not> trueBond attempted \<and> ((\<exists> x. laterObstacle x \<and> trueBond x))"
  using assms by blast

lemma a_failure_of_an_essential_condition_identifies_a_constitutive_ground_for_failure_of_the_whole:
  fixes attempt :: "'e"
    and condition :: "'f"
    and requires :: "'f \<Rightarrow> bool"
    and satisfied :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and constituted :: "'e \<Rightarrow> bool"
  assumes "requires condition"
      "\<not> satisfied attempt condition"
      "(\<forall> x. constituted x \<longrightarrow> (\<forall> c. requires c \<longrightarrow> satisfied x c))"
  shows "\<not> constituted attempt"
  using assms by blast

lemma arbitrarily_many_distinguishable_occurrences_can_share_a_single_general_impediment:
  fixes i :: historical_marital_impediment and n m :: nat
  assumes "n \<noteq> m"
  shows "(i,n) \<noteq> (i,m) \<and> fst (i,n) = fst (i,m)"
  using assms by simp

end
