theory Civil_And_Ecclesial_Unity_Disputed
  imports Roles_In_A_Quarrel_And_The_Causes_Of_Anger_Disputed Charity_And_Civic_Unity
begin

lemma the_objection_from_isidore_requires_causing_discord_and_the_discord_caused_to_have_the_same_moral_kind:
  fixes causes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and kind :: "'a \<Rightarrow> 'k"
    and sedition discord :: "'a"
  assumes "causes sedition discord"
    "\<forall> a b. causes a b \<longrightarrow> kind a = kind b"
  shows "kind sedition = kind discord"
  using assms by blast

lemma a_shared_description_as_division_would_identify_schism_and_sedition_only_if_it_fixed_their_kind:
  fixes divides :: "'a \<Rightarrow> bool"
    and kind :: "'a \<Rightarrow> 'k"
    and schism sedition :: "'a"
  assumes "divides schism"
    "divides sedition"
    "\<forall> a b. divides a \<longrightarrow> divides b \<longrightarrow> kind a = kind b"
  shows "kind schism = kind sedition"
  using assms by blast

lemma omission_from_gregorys_capital_list_excludes_a_distinct_kind_only_if_both_levels_exhaust_the_kinds:
  fixes namedCapital namedDaughter specialKind :: "'v \<Rightarrow> bool"
    and sedition :: "'v"
  assumes "\<not> namedCapital sedition \<and> \<not> namedDaughter sedition"
    "\<forall> v. specialKind v \<longrightarrow> namedCapital v \<or> namedDaughter v"
  shows "\<not> specialKind sedition"
  using assms by blast

lemma the_separate_name_in_second_corinthians_supports_the_opposing_reading_of_a_distinct_kind:
  fixes separatelyNamed indicatesKind :: "'v \<Rightarrow> bool"
    and sedition :: "'v"
  assumes "separatelyNamed sedition"
    "\<forall> v. separatelyNamed v \<longrightarrow> indicatesKind v"
  shows "indicatesKind sedition"
  using assms by blast

lemma the_division_is_specified_by_the_common_good_of_the_parts_whose_unity_is_lost:
  fixes opposedGood :: "'a \<Rightarrow> 'g"
    and privateQuarrel civicBreach :: "'a"
    and privateAccord civicUnity :: "'g"
  assumes "opposedGood privateQuarrel = privateAccord"
    "opposedGood civicBreach = civicUnity"
    "privateAccord \<noteq> civicUnity"
  shows "privateQuarrel \<noteq> civicBreach"
  using assms by (rule civil_peace_is_a_distinct_good_whose_rupture_has_a_distinct_object)

lemma the_ecclesial_and_civic_objects_of_unity_distinguish_a_scission_in_each_community:
  fixes opposedGood :: "'a \<Rightarrow> 'g"
    and schism sedition :: "'a"
    and churchUnity civicUnity :: "'g"
  assumes "opposedGood schism = churchUnity"
    "opposedGood sedition = civicUnity"
    "churchUnity \<noteq> civicUnity"
  shows "schism \<noteq> sedition"
  using assms by metis

lemma co_membership_in_the_general_kind_of_discord_does_not_identify_two_specifically_different_ruptures:
  fixes divisionAmongParts discord :: "'a \<Rightarrow> bool"
    and schism sedition :: "'a"
  assumes "divisionAmongParts schism"
    "divisionAmongParts sedition"
    "\<forall> a. divisionAmongParts a \<longrightarrow> discord a"
    "schism \<noteq> sedition"
  shows "discord schism \<and> discord sedition \<and> schism \<noteq> sedition"
  using assms by blast

lemma the_objection_from_the_larger_class_requires_a_permissible_example_to_share_the_specific_object_at_issue:
  fixes disputedAct sedition mortal :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "disputedAct act \<and> \<not> mortal act"
    "sedition act"
  shows "\<not> (\<forall> a. sedition a \<longrightarrow> mortal a)"
  using assms by blast

lemma the_objection_from_innocent_disagreement_requires_an_innocent_case_of_the_relevant_species:
  fixes disagrees faultsCivicUnity wrongful :: "'a \<Rightarrow> bool"
    and dissent :: "'a"
  assumes "disagrees dissent"
    "\<not> wrongful dissent"
    "\<forall> a. disagrees a \<longrightarrow> faultsCivicUnity a"
  shows "\<exists> a. faultsCivicUnity a \<and> \<not> wrongful a"
  using assms by blast

lemma the_objection_about_tyranny_pivots_on_identifying_any_disagreement_in_a_population_with_a_fault_against_its_common_good:
  fixes involvesDisagreement seeksCommonGood seditious wrongful :: "'a \<Rightarrow> bool"
    and civicAct :: "'a"
  assumes "involvesDisagreement civicAct"
    "seeksCommonGood civicAct"
    "\<not> wrongful civicAct"
    "\<forall> a. involvesDisagreement a \<longrightarrow> seditious a"
  shows "\<exists> a. seeksCommonGood a \<and> seditious a \<and> \<not> wrongful a"
  using assms by blast

lemma the_contrary_authority_reads_the_paulinian_prohibition_in_the_company_of_mortal_faults:
  fixes inCondemnedGroup graveInKind :: "'v \<Rightarrow> bool"
    and sedition :: "'v"
  assumes "inCondemnedGroup sedition"
    "\<forall> v. inCondemnedGroup v \<longrightarrow> graveInKind v"
  shows "graveInKind sedition"
  using assms by blast

lemma acting_for_common_utility_and_intending_its_rupture_receive_different_descriptions:
  fixes disputes intendsRupture seditious :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "disputes caseAtIssue"
    "\<not> intendsRupture caseAtIssue"
    "\<forall> a. seditious a \<longrightarrow> intendsRupture a"
  shows "disputes caseAtIssue \<and> \<not> seditious caseAtIssue"
  using assms by (rule disagreement_alone_does_not_establish_opposition_to_the_common_good)

lemma an_innocent_disagreement_over_a_doubtful_good_does_not_cover_rejection_of_a_manifest_common_good:
  fixes opposesManifestGood doubtfulMatter certainlyWrong :: "'a \<Rightarrow> bool"
    and civicRupture disputedMeans :: "'a"
  assumes "opposesManifestGood civicRupture"
    "doubtfulMatter disputedMeans"
    "\<forall> a. doubtfulMatter a \<longrightarrow> \<not> opposesManifestGood a"
    "\<forall> a. opposesManifestGood a \<longrightarrow> certainlyWrong a"
  shows "certainlyWrong civicRupture \<and> \<not> opposesManifestGood disputedMeans"
  using assms by blast

lemma the_private_advantage_of_a_ruler_and_the_common_good_of_a_community_are_distinct_criteria_for_judging_a_regime:
  fixes onlyPrivateBenefit orderedToCommonGood justRegime :: "'r \<Rightarrow> bool"
    and regime :: "'r"
  assumes "onlyPrivateBenefit regime"
    "\<forall> r. onlyPrivateBenefit r \<longrightarrow> \<not> orderedToCommonGood r"
    "\<forall> r. justRegime r \<longrightarrow> orderedToCommonGood r"
  shows "\<not> justRegime regime"
  using assms by blast

end
