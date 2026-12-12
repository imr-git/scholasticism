theory Aquinas_SupplementAdoptionAndSuccession
  imports Aquinas_SupplementSponsorsAndFamilies
begin

lemma a_case_without_transfer_of_household_power_refutes_a_definition_that_requires_that_transfer_in_every_adoption:
  fixes adopter :: "'e"
    and adoption transfersPower :: "'e \<Rightarrow> bool"
  assumes "adoption adopter \<and> \<not> transfersPower adopter"
  shows "\<not> ((\<forall> x. adoption x \<longrightarrow> transfersPower x))"
  using assms by blast

lemma the_absence_of_inheritance_in_one_adoption_requires_a_restricted_understanding_of_the_parental_duty_to_provide:
  fixes caseAtIssue :: "'e"
    and adopted succeeds :: "'e \<Rightarrow> bool"
  assumes "adopted caseAtIssue \<and> \<not> succeeds caseAtIssue"
  shows "\<not> ((\<forall> x. adopted x \<longrightarrow> succeeds x))"
  using assms by blast

lemma an_asymmetry_between_generative_capacity_and_legal_power_precludes_identifying_their_conditions:
  fixes person :: "'e"
    and canGenerate mayAdopt :: "'e \<Rightarrow> bool"
  assumes "canGenerate person \<and> \<not> mayAdopt person"
  shows "\<not> ((\<forall> x. canGenerate x \<longrightarrow> mayAdopt x))"
  using assms by blast

lemma a_proposed_preference_for_those_wholly_unable_to_generate_conflicts_with_the_restriction_recorded_in_the_historical_rule:
  fixes person :: "'e"
    and unableToGenerate mayAdopt :: "'e \<Rightarrow> bool"
  assumes "unableToGenerate person"
      "\<not> mayAdopt person"
  shows "\<not> ((\<forall> x. unableToGenerate x \<longrightarrow> mayAdopt x))"
  using assms by blast

lemma the_baptismal_age_example_reaches_adoption_only_if_the_two_institutions_have_identical_age_constraints:
  fixes young older :: "'e"
    and canBaptize canAdopt :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "canBaptize young older"
      "\<not> canAdopt young older"
  shows "\<not> ((\<forall> x y. canBaptize x y \<longrightarrow> canAdopt x y))"
  using assms by blast

lemma equating_all_adoptive_placements_with_the_first_generation_would_exclude_the_grandchild_position_in_the_definition:
  fixes person :: "'e"
    and placedAsChild placedAsGrandchild :: "'e \<Rightarrow> bool"
  assumes "placedAsChild person"
      "(\<forall> x. placedAsChild x \<longrightarrow> \<not> placedAsGrandchild x)"
  shows "\<not> placedAsGrandchild person"
  using assms by blast

lemma charity_for_a_relative_would_determine_eligibility_for_adoption_only_if_legal_succession_followed_the_same_order_as_affection:
  fixes relative outsider :: "'e"
    and affection :: "'e \<Rightarrow> nat"
    and preferredForAdoption :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "affection outsider < affection relative"
      "(\<forall> x y. affection x < affection y \<longrightarrow> preferredForAdoption y x)"
  shows "preferredForAdoption relative outsider"
  using assms by blast

datatype historical_form_of_adoption = Adrogation | SimpleAdoption
datatype authorizing_office = PrincelyOffice | MagistratesOffice
datatype reported_adoption_effects = AdoptionEffects authorizing_office bool bool bool bool
fun legal_effects_in_text :: "historical_form_of_adoption \<Rightarrow> reported_adoption_effects" where
 "legal_effects_in_text Adrogation = AdoptionEffects PrincelyOffice True True True True" |
 "legal_effects_in_text SimpleAdoption = AdoptionEffects MagistratesOffice False False False False"
fun office_for_adoption :: "reported_adoption_effects \<Rightarrow> authorizing_office" where
 "office_for_adoption (AdoptionEffects office independent transfers succeeds protected) = office"
lemma adrogation_and_simple_adoption_have_different_authorizations_powers_and_inheritance_consequences_in_the_source:
 "legal_effects_in_text Adrogation = AdoptionEffects PrincelyOffice True True True True \<and>
  legal_effects_in_text SimpleAdoption = AdoptionEffects MagistratesOffice False False False False \<and>
  office_for_adoption (legal_effects_in_text Adrogation) \<noteq> office_for_adoption (legal_effects_in_text SimpleAdoption)"
 by simp

lemma a_special_princely_concession_is_the_only_recourse_under_the_stated_rule_when_ordinary_dispositive_capacity_is_absent:
  fixes person :: "'e"
    and ordinaryCapacity grantedException mayAdopt :: "'e \<Rightarrow> bool"
  assumes "\<not> ordinaryCapacity person"
      "(\<forall> x. mayAdopt x \<longrightarrow> ordinaryCapacity x \<or> grantedException x)"
  shows "mayAdopt person \<longrightarrow> grantedException person"
  using assms by blast

lemma rights_attributed_to_other_heirs_can_supply_a_separate_ground_for_the_historical_restriction:
  fixes estate :: "'e"
    and reservedToKin freelyAssignable :: "'e \<Rightarrow> bool"
  assumes "reservedToKin estate"
      "(\<forall> x. reservedToKin x \<longrightarrow> \<not> freelyAssignable x)"
  shows "\<not> freelyAssignable estate"
  using assms by blast

lemma requiring_a_positive_age_gap_for_legal_adoption_rules_out_a_younger_adopter_despite_the_baptismal_example:
  fixes adopter adoptee gap :: "nat"
  assumes "0 < gap"
      "adoptee + gap \<le> adopter"
  shows "adoptee < adopter"
  using assms by arith

lemma a_successor_can_be_placed_in_a_grandchilds_vacancy_when_the_legal_replacement_preserves_the_vacant_generation:
  fixes lost replacement :: "'e"
    and generation :: "'e \<Rightarrow> nat"
  assumes "generation lost = 2"
      "generation replacement = generation lost"
  shows "generation replacement = 2"
  using assms by simp

lemma kinship_in_blood_and_being_outside_the_succession_can_coexist_in_one_eligible_candidate:
  fixes relative :: "'e"
    and bloodRelative hasIndependentSuccessionRight :: "'e \<Rightarrow> bool"
  assumes "bloodRelative relative \<and> \<not> hasIndependentSuccessionRight relative"
  shows "((\<exists> x. bloodRelative x \<and> \<not> hasIndependentSuccessionRight x)) \<and> \<not> ((\<forall> x. bloodRelative x \<longrightarrow> hasIndependentSuccessionRight x))"
  using assms by blast

lemma a_parish_priests_spiritual_care_does_not_make_every_parishioner_an_affine_of_his_family:
  fixes parishioner :: "'e"
    and underPastoralCare legallyRelated :: "'e \<Rightarrow> bool"
  assumes "underPastoralCare parishioner \<and> \<not> legallyRelated parishioner"
  shows "\<not> ((\<forall> x. underPastoralCare x \<longrightarrow> legallyRelated x))"
  using assms by blast

lemma a_benefit_alone_does_not_create_a_household_relation_and_so_cannot_explain_adoption_if_it_were_nothing_more:
  fixes act :: "'e"
    and onlyBenefaction createsLegalTie :: "'e \<Rightarrow> bool"
  assumes "onlyBenefaction act"
      "(\<forall> x. onlyBenefaction x \<longrightarrow> \<not> createsLegalTie x)"
  shows "\<not> createsLegalTie act"
  using assms by blast

lemma a_teacher_or_nurse_can_supply_parental_services_without_incurring_the_legal_relation_for_adoption:
  fixes teacher nurse :: "'e"
    and suppliesService legallyRelated :: "'e \<Rightarrow> bool"
  assumes "suppliesService teacher \<and> \<not> legallyRelated teacher"
      "suppliesService nurse \<and> \<not> legallyRelated nurse"
  shows "\<not> ((\<forall> x. suppliesService x \<longrightarrow> legallyRelated x)) \<and> suppliesService nurse"
  using assms by blast

lemma civil_origin_rules_out_a_sacramental_consequence_only_if_the_church_never_adopts_the_same_prohibition:
  fixes rule :: "'e"
    and civil affectsMarriage :: "'e \<Rightarrow> bool"
  assumes "civil rule"
      "(\<forall> x. civil x \<longrightarrow> \<not> affectsMarriage x)"
  shows "\<not> affectsMarriage rule"
  using assms by blast

lemma the_definition_of_legal_kinship_combines_with_the_impediment_principle_to_give_a_bar_in_the_eligible_cases:
  fixes pair :: "'e"
    and linkedByAdoption legalKin barred :: "'e \<Rightarrow> bool"
  assumes "linkedByAdoption pair"
      "(\<forall> x. linkedByAdoption x \<longrightarrow> legalKin x)"
      "(\<forall> x. legalKin x \<longrightarrow> barred x)"
  shows "barred pair"
  using assms by blast

lemma the_reported_authority_names_an_adoptive_child_and_natural_child_as_a_prohibited_pair:
  fixes child sibling :: "'e"
    and siblingInAdoptiveHouse mayMarry :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "siblingInAdoptiveHouse child sibling"
      "(\<forall> x y. siblingInAdoptiveHouse x y \<longrightarrow> \<not> mayMarry x y)"
  shows "\<not> mayMarry child sibling"
  using assms by blast

lemma ordinary_services_that_do_not_create_the_required_household_exposure_fail_to_generate_its_specific_impediment:
  fixes spiritualCare benefaction instruction :: "'e"
    and sharedHousehold givesSpecificBar :: "'e \<Rightarrow> bool"
  assumes "\<not> sharedHousehold spiritualCare \<and> \<not> sharedHousehold benefaction \<and> \<not> sharedHousehold instruction"
      "(\<forall> x. givesSpecificBar x \<longrightarrow> sharedHousehold x)"
  shows "\<not> givesSpecificBar spiritualCare \<and> \<not> givesSpecificBar benefaction \<and> \<not> givesSpecificBar instruction"
  using assms by blast

lemma a_civil_prohibition_without_ecclesiastical_approval_is_insufficient_on_the_authors_account_of_a_marital_impediment:
  fixes prohibition :: "'e"
    and civil approvedByChurch bindingInMarriage :: "'e \<Rightarrow> bool"
  assumes "civil prohibition"
      "\<not> approvedByChurch prohibition"
      "(\<forall> x. bindingInMarriage x \<longrightarrow> approvedByChurch x)"
  shows "civil prohibition \<and> \<not> bindingInMarriage prohibition"
  using assms by blast

end
