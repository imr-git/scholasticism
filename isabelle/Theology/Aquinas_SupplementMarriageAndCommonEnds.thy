theory Aquinas_SupplementMarriageAndCommonEnds
  imports Aquinas_SupplementPastoralDressAndSigns
begin

lemma absence_of_a_fixed_union_in_one_animal_kind_defeats_the_test_that_animal_behavior_must_be_uniform:
  fixes otherKind :: "'e"
    and practicesFixedUnion :: "'e \<Rightarrow> bool"
    and naturalLaw :: "bool"
  assumes "\<not> practicesFixedUnion otherKind"
      "naturalLaw \<longrightarrow> (\<forall> kind. practicesFixedUnion kind)"
  shows "\<not> naturalLaw"
  using assms by blast

lemma ciceros_account_defeats_a_rule_requiring_actual_marriage_in_every_historical_condition:
  fixes earliestPeople :: "'e"
    and contractedMarriage recognizedOffspring :: "'e \<Rightarrow> bool"
    and naturalLaw :: "bool"
  assumes "\<not> recognizedOffspring earliestPeople"
      "(\<forall> p. contractedMarriage p \<longrightarrow> recognizedOffspring p)"
      "naturalLaw \<longrightarrow> (\<forall> p. contractedMarriage p)"
  shows "\<not> naturalLaw"
  using assms by blast

lemma different_forms_of_celebration_undermine_a_natural_law_claim_only_if_it_requires_uniform_legal_forms:
  fixes firstPeople secondPeople :: "'e"
    and ceremony :: "'e \<Rightarrow> 'f"
    and naturalLaw :: "bool"
  assumes "ceremony firstPeople \<noteq> ceremony secondPeople"
      "naturalLaw \<longrightarrow> (\<forall> x y. ceremony x = ceremony y)"
  shows "\<not> naturalLaw"
  using assms by blast

lemma generation_outside_a_bond_refutes_the_bonds_necessity_for_generation_alone:
  fixes birth :: "'e"
    and generated withinBond :: "'e \<Rightarrow> bool"
  assumes "generated birth \<and> \<not> withinBond birth"
  shows "\<not> ((\<forall> x. generated x \<longrightarrow> withinBond x))"
  using assms by blast

lemma the_juristic_description_applies_to_marriage_under_its_express_identification_of_the_union:
  fixes union marriage :: "'e"
    and ofNaturalLaw :: "'e \<Rightarrow> bool"
  assumes "ofNaturalLaw union"
      "union = marriage"
  shows "ofNaturalLaw marriage"
  using assms by blast

lemma the_conjugal_inclination_is_positive_if_the_political_inclination_is_positive_and_the_conjugal_greater:
  fixes conjugal political :: "'e"
    and inclination :: "'e \<Rightarrow> nat"
  assumes "0 < inclination political"
      "inclination political < inclination conjugal"
  shows "0 < inclination conjugal"
  using assms by auto

lemma the_childs_long_term_formation_and_household_assistance_give_two_distinct_reasons_for_a_determinate_association:
  fixes child :: "'e"
    and broughtToVirtue educated knownCarers stableAssociation :: "'e \<Rightarrow> bool"
    and householdNeeds commonWork :: "bool"
  assumes "broughtToVirtue child"
      "(\<forall> x. broughtToVirtue x \<longrightarrow> educated x)"
      "(\<forall> x. educated x \<longrightarrow> knownCarers x)"
      "(\<forall> x. knownCarers x \<longrightarrow> stableAssociation x)"
      "householdNeeds"
      "householdNeeds \<longrightarrow> commonWork"
  shows "(educated child \<and> stableAssociation child) \<and> commonWork"
  using assms by blast

lemma variation_in_duration_of_dependence_yields_distinct_pairing_requirements_under_the_same_end_of_rearing:
  fixes independent bird human :: "'e"
    and periodRequiredForBothCarers pairingPeriod :: "'e \<Rightarrow> nat"
  assumes "periodRequiredForBothCarers independent = 0"
      "0 < periodRequiredForBothCarers bird"
      "periodRequiredForBothCarers bird < periodRequiredForBothCarers human"
      "(\<forall> x. pairingPeriod x = periodRequiredForBothCarers x)"
  shows "pairingPeriod independent = 0 \<and> 0 < pairingPeriod bird \<and> pairingPeriod bird < pairingPeriod human"
  using assms by auto

lemma a_local_absence_of_marriage_and_its_presence_at_human_origins_are_compatible_with_a_common_inclination:
  fixes earlyPeople firstFamily :: "'e"
    and inclined actualMarriage :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. inclined p)"
      "\<not> actualMarriage earlyPeople"
      "actualMarriage firstFamily"
  shows "((\<exists> p. inclined p \<and> \<not> actualMarriage p)) \<and> ((\<exists> p. actualMarriage p)) \<and> \<not> ((\<forall> p. \<not> actualMarriage p))"
  using assms by blast

lemma a_common_principle_can_determine_different_practices_through_the_conditions_to_which_it_applies:
  fixes firstPeople secondPeople :: "'e"
    and circumstance :: "'e \<Rightarrow> 'f"
    and application :: "'f \<Rightarrow> 'g"
    and practice :: "'e \<Rightarrow> 'g"
  assumes "(\<forall> p. practice p = application (circumstance p))"
      "application (circumstance firstPeople) \<noteq> application (circumstance secondPeople)"
  shows "((\<forall> p. practice p = application (circumstance p))) \<and> practice firstPeople \<noteq> practice secondPeople"
  using assms by auto

lemma an_obligation_of_long_term_care_can_be_necessary_for_formation_without_being_necessary_for_begetting:
  fixes child :: "'e"
    and begotten wellFormed determinateBond :: "'e \<Rightarrow> bool"
  assumes "begotten child \<and> \<not> determinateBond child"
      "(\<forall> x. wellFormed x \<longrightarrow> determinateBond x)"
  shows "\<not> ((\<forall> x. begotten x \<longrightarrow> determinateBond x)) \<and> ((\<forall> x. wellFormed x \<longrightarrow> determinateBond x))"
  using assms by blast

lemma continued_force_yields_a_personal_command_only_on_a_premise_preserving_its_original_personal_scope:
  fixes original laterTime :: "'e"
    and inForce obligesEach :: "'e \<Rightarrow> bool"
  assumes "obligesEach original"
      "inForce laterTime"
      "(\<forall> t. inForce t \<longrightarrow> obligesEach original \<longrightarrow> obligesEach t)"
  shows "obligesEach laterTime"
  using assms by blast

lemma a_natural_inclination_yields_a_permanent_individual_precept_only_if_its_object_is_an_individual_perfection:
  fixes marriage :: "'e"
    and natural obligatoryForEach :: "'e \<Rightarrow> bool"
  assumes "natural marriage"
      "(\<forall> x. natural x \<longrightarrow> obligatoryForEach x)"
  shows "obligatoryForEach marriage"
  using assms by blast

lemma the_common_goods_greater_dignity_would_transfer_a_universal_duty_only_under_a_further_rule:
  fixes nutrition reproduction :: "'e"
    and rank :: "'e \<Rightarrow> nat"
    and universallyObligatory :: "'e \<Rightarrow> bool"
  assumes "universallyObligatory nutrition"
      "rank nutrition < rank reproduction"
      "(\<forall> x y. rank x < rank y \<longrightarrow> universallyObligatory x \<longrightarrow> universallyObligatory y)"
  shows "universallyObligatory reproduction"
  using assms by blast

lemma universal_abstention_would_frustrate_reproduction_but_personal_freedom_gives_that_outcome_only_with_an_additional_inference:
  fixes freelyMayAbstain marries :: "'e \<Rightarrow> bool"
    and continuedGeneration :: "bool"
  assumes "(\<forall> x. freelyMayAbstain x)"
      "((\<forall> x. freelyMayAbstain x)) \<longrightarrow> (\<forall> x. \<not> marries x)"
      "continuedGeneration \<longrightarrow> (\<exists> x. marries x)"
  shows "\<not> continuedGeneration"
  using assms by blast

lemma pauls_recommendation_of_one_unmarried_course_conflicts_with_a_universal_command_to_contract_marriage:
  fixes virgin :: "'e"
    and praisedUnmarried transgresses :: "'e \<Rightarrow> bool"
    and generalCommand :: "bool"
  assumes "praisedUnmarried virgin"
      "(\<forall> x. praisedUnmarried x \<longrightarrow> \<not> transgresses x)"
      "generalCommand \<longrightarrow> transgresses virgin"
  shows "\<not> generalCommand"
  using assms by blast

lemma the_special_reward_for_virginity_provides_a_counterexample_to_an_obligation_of_marriage_for_each_person:
  fixes virgin :: "'e"
    and speciallyRewarded transgressesByVirginity :: "'e \<Rightarrow> bool"
  assumes "speciallyRewarded virgin"
      "(\<forall> x. speciallyRewarded x \<longrightarrow> \<not> transgressesByVirginity x)"
  shows "\<not> ((\<forall> x. transgressesByVirginity x))"
  using assms by blast

datatype common_service = AgriculturalService | BuildingService | FamilyService | ContemplativeService
datatype member_with_service = FarmingMember | BuildingMember | HouseholdMember | ContemplativeMember
fun assigned_service :: "member_with_service \<Rightarrow> common_service" where
  "assigned_service FarmingMember = AgriculturalService" |
  "assigned_service BuildingMember = BuildingService" |
  "assigned_service HouseholdMember = FamilyService" |
  "assigned_service ContemplativeMember = ContemplativeService"

lemma a_distribution_of_four_necessary_services_can_meet_every_common_need_without_assigning_every_service_to_every_person:
  "(\<forall> s. \<exists> person. assigned_service person = s) \<and> (\<forall> person. \<not> (\<forall> s. assigned_service person = s))"
proof
  show "\<forall> s. \<exists> person. assigned_service person = s"
    by (metis assigned_service.simps common_service.exhaust)
  show "\<forall> person. \<not> (\<forall> s. assigned_service person = s)"
    by (metis common_service.distinct(1))
qed

lemma a_common_precept_can_persist_when_its_circumstantial_application_to_every_individual_ceases:
  fixes sparse populated :: "'e"
    and preceptInForce commonNeedRequiresEach :: "'e \<Rightarrow> bool"
    and individuallyBound :: "'e \<Rightarrow> bool"
  assumes "preceptInForce sparse \<and> preceptInForce populated"
      "commonNeedRequiresEach sparse \<and> \<not> commonNeedRequiresEach populated"
      "(\<forall> t. individuallyBound t \<longleftrightarrow> preceptInForce t \<and> commonNeedRequiresEach t)"
  shows "individuallyBound sparse \<and> \<not> individuallyBound populated \<and> preceptInForce populated"
  using assms by blast

lemma individual_capacity_for_different_vocations_can_coexist_with_actual_marriages_and_contemplative_lives:
  fixes householder contemplative :: "'e"
    and freeToAbstain marries contemplates :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. freeToAbstain x)"
      "marries householder"
      "contemplates contemplative \<and> \<not> marries contemplative"
  shows "((\<forall> x. freeToAbstain x)) \<and> ((\<exists> x. marries x)) \<and> ((\<exists> x. contemplates x \<and> \<not> marries x))"
  using assms by blast

end
