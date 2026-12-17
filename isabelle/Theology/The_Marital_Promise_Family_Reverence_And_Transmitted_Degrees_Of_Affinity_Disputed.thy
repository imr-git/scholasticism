theory The_Marital_Promise_Family_Reverence_And_Transmitted_Degrees_Of_Affinity_Disputed
  imports Lombard_Mixed_Worship_Affinity_And_Sponsorship_Arguments Historical_Guardianship_Overlapping_Legal_Terms_And_Personal_Consent_Disputed
begin

lemma different_conditions_of_a_second_party_leave_open_a_common_breach_of_fidelity_by_the_married_party:
  fixes breaksFidelity :: "'a \<Rightarrow> bool"
    and otherCondition :: "'a \<Rightarrow> 'k"
    and first second :: "'a"
  assumes "breaksFidelity first \<and> breaksFidelity second"
    "otherCondition first \<noteq> otherCondition second"
  shows "\<not> (\<forall> a b. breaksFidelity a \<longrightarrow> breaksFidelity b \<longrightarrow> otherCondition a = otherCondition b)"
  using assms by blast

lemma the_rhetorical_use_of_adulter_for_a_spouses_excess_is_insufficient_for_the_strict_breach_of_fidelity:
  fixes calledAdultery breachesPromise :: "'a \<Rightarrow> bool"
    and maritalCase :: "'a"
  assumes "calledAdultery maritalCase \<and> \<not> breachesPromise maritalCase"
  shows "\<not> (\<forall> a. calledAdultery a \<longleftrightarrow> breachesPromise a)"
  by (rule retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain[where broadPolitical=calledAdultery and narrowPolitical=breachesPromise and legislativeOffice=maritalCase, OF assms])

lemma two_medieval_categories_involving_a_relationship_to_another_person_need_not_involve_the_same_relationship:
  fixes relation :: "'a \<Rightarrow> 'r"
    and first second :: "'a"
    and marriage guardianship :: "'r"
  assumes "relation first = marriage"
    "relation second = guardianship"
    "marriage \<noteq> guardianship"
  shows "relation first \<noteq> relation second"
  using assms by metis

lemma leos_definition_treats_breach_of_the_marital_compact_as_an_additional_relational_wrong:
  fixes adulterous breachesPact relationalWrong :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "adulterous act"
    "\<forall> a. adulterous a \<longrightarrow> breachesPact a"
    "\<forall> a. breachesPact a \<longrightarrow> relationalWrong a"
  shows "relationalWrong act"
  by (rule adultery_includes_the_violation_of_an_existing_marital_bond[where adulterous=adulterous and intrudesOnMarriage=breachesPact and additionalRelationalWrong=relationalWrong and act=act, OF assms])

lemma one_act_can_be_named_by_the_married_agents_breach_and_by_an_additional_condition_of_the_other_party:
  fixes breaksOwnBond otherStatus :: "'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "breaksOwnBond first \<and> otherStatus first"
    "breaksOwnBond second \<and> \<not> otherStatus second"
  shows "(\<exists> a. breaksOwnBond a \<and> otherStatus a) \<and> \<not> (\<forall> a. breaksOwnBond a \<longrightarrow> otherStatus a)"
  by (rule accidentally_conjoined_species_can_diverge[where theft=breaksOwnBond and adulterousPurpose=otherStatus and both=first and other=second, OF assms])

lemma what_aquinas_considers_an_inordinate_use_within_marriage_does_not_thereby_breach_exclusivity:
  fixes describedAsMisuse breaksFidelity :: "'a \<Rightarrow> bool"
    and caseInMarriage :: "'a"
  assumes "describedAsMisuse caseInMarriage"
    "\<not> breaksFidelity caseInMarriage"
  shows "\<not> (\<forall> a. describedAsMisuse a \<longrightarrow> breaksFidelity a)"
  using assms by blast

lemma an_existing_marital_obligation_and_a_guardians_role_in_a_future_arrangement_are_distinct_in_aquinass_account:
  fixes concernsMarriage alreadyMarried :: "'r \<Rightarrow> bool"
    and bond custody :: "'r"
  assumes "concernsMarriage bond \<and> concernsMarriage custody"
    "alreadyMarried bond \<and> \<not> alreadyMarried custody"
  shows "concernsMarriage bond \<and> concernsMarriage custody \<and> bond \<noteq> custody"
  using assms by metis

lemma an_etymology_from_the_privative_of_chastity_need_not_fix_the_proper_range_of_incestus:
  fixes broadlyUnchaste violatesKinship :: "'a \<Rightarrow> bool"
    and other :: "'a"
  assumes "broadlyUnchaste other \<and> \<not> violatesKinship other"
  shows "\<not> (\<forall> a. broadlyUnchaste a \<longleftrightarrow> violatesKinship a)"
  by (rule retaining_a_common_name_for_one_member_of_a_division_need_not_identify_that_member_with_the_whole_domain[where broadPolitical=broadlyUnchaste and narrowPolitical=violatesKinship and legislativeOffice=other, OF assms])

lemma distinct_relations_of_blood_and_affinity_can_supply_a_common_normative_consideration:
  fixes ground :: "'r \<Rightarrow> 'g"
    and blood affinal :: "'r"
  assumes "blood \<noteq> affinal"
    "ground blood = ground affinal"
  shows "\<not> (\<forall> r s. r \<noteq> s \<longrightarrow> ground r \<noteq> ground s)"
  using assms by blast

lemma variation_across_periods_in_a_rule_for_one_degree_does_not_itself_establish_variation_in_every_kinship_rule:
  fixes changesAcrossPeriods :: "'r \<Rightarrow> bool"
    and remote immediate :: "'r"
  assumes "changesAcrossPeriods remote"
    "\<not> changesAcrossPeriods immediate"
  shows "(\<exists> r. changesAcrossPeriods r) \<and> \<not> (\<forall> r. changesAcrossPeriods r)"
  using assms by blast

lemma a_prior_family_obligation_distinguishes_the_kinship_case_under_the_articles_measure_of_reverence:
  fixes closeKin owesReverence standingDebt :: "'p \<Rightarrow> bool"
    and relative :: "'p"
  assumes "closeKin relative"
    "\<forall> p. closeKin p \<longrightarrow> owesReverence p"
    "\<forall> p. owesReverence p \<longrightarrow> standingDebt p"
  shows "standingDebt relative"
  by (rule kinship_can_supply_an_additional_ground_for_an_obligation_of_reverence[where closeKin=closeKin and owesFamilyReverence=owesReverence and standingDebt=standingDebt and relative=relative, OF assms])

lemma the_special_application_of_a_privative_name_depends_on_aquinas_assigning_distinctive_intensity_and_opportunity_to_its_case:
  fixes frequentProximity markedIntensity emphaticName :: "'r \<Rightarrow> bool"
    and kinshipCase :: "'r"
  assumes "frequentProximity kinshipCase"
    "markedIntensity kinshipCase"
    "\<forall> r. frequentProximity r \<longrightarrow> markedIntensity r \<longrightarrow> emphaticName r"
  shows "emphaticName kinshipCase"
  using assms by blast

lemma a_degree_based_rule_applies_to_affinal_relatives_through_the_corresponding_blood_relationship_in_lombards_worked_example:
  fixes sister nephew grandchild :: "'p"
    and degreeBySpouse affinityDegree :: "'p \<Rightarrow> nat"
    and norm :: "nat \<Rightarrow> bool"
  assumes "\<forall> p. affinityDegree p = degreeBySpouse p"
    "degreeBySpouse sister = 1"
    "degreeBySpouse nephew = 2"
    "degreeBySpouse grandchild = 3"
  shows "(norm (affinityDegree sister) \<and> norm (affinityDegree nephew) \<and> norm (affinityDegree grandchild)) \<longleftrightarrow> (norm 1 \<and> norm 2 \<and> norm 3)"
proof -
  have degrees: "affinityDegree sister = 1 \<and> affinityDegree nephew = 2 \<and> affinityDegree grandchild = 3"
    by (rule the_one_flesh_affinity_rule_assigns_the_spouses_relatives_the_corresponding_degrees_without_making_them_blood_relatives[where bloodDegreeBySpouse=degreeBySpouse, OF assms])
  then show ?thesis by auto
qed

lemma the_claim_of_an_intrinsic_immediate_obligation_leaves_the_extent_of_some_more_remote_restrictions_open_to_historical_determination:
  fixes forbidden :: "'d \<Rightarrow> 't \<Rightarrow> bool"
    and immediate remote :: "'d"
    and early later :: "'t"
  assumes "\<forall> t. forbidden immediate t"
    "\<not> forbidden remote early"
    "forbidden remote later"
  shows "(forbidden immediate early \<and> forbidden immediate later) \<and> (\<not> forbidden remote early \<and> forbidden remote later)"
  using assms by blast

end
