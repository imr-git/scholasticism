theory The_Uses_Of_Piety_And_The_Needs_Of_Parents_Disputed
  imports Service_Speech_And_Restitution_After_An_Invalid_Grant_Disputed Piety_And_Relations
begin

lemma augustines_use_of_piety_for_divine_worship_excludes_parental_piety_only_if_the_word_has_one_exclusive_use:
  fixes addressedByPiety :: "'r \<Rightarrow> bool"
    and god parent :: "'r"
  assumes "\<forall> r. addressedByPiety r \<longrightarrow> r = god"
    "parent \<noteq> god"
  shows "\<not> addressedByPiety parent"
  using assms by blast

lemma the_general_scope_of_mercy_does_not_by_itself_exclude_a_specific_debt_of_piety:
  fixes eligibleForMercy specificDebt :: "'p \<Rightarrow> bool"
    and stranger :: "'p"
  assumes "eligibleForMercy stranger"
    "\<not> specificDebt stranger"
  shows "\<not> (\<forall> p. eligibleForMercy p \<longrightarrow> specificDebt p)"
  using assms by blast

lemma taking_every_basis_of_friendship_as_a_basis_of_piety_would_extend_the_term_beyond_kin_and_fellow_citizens:
  fixes groundsFriendship groundsPiety kinOrCivic :: "'r \<Rightarrow> bool"
    and otherAssociation :: "'r"
  assumes "groundsFriendship otherAssociation"
    "\<not> kinOrCivic otherAssociation"
    "\<forall> r. groundsFriendship r \<longrightarrow> groundsPiety r"
  shows "\<exists> r. groundsPiety r \<and> \<not> kinOrCivic r"
  using assms by blast

lemma ciceros_definition_extends_office_and_care_to_people_related_by_blood_or_attached_to_country:
  fixes kin friendOfCountry owedService :: "'p \<Rightarrow> bool"
    and relative ally :: "'p"
  assumes "kin relative"
    "friendOfCountry ally"
    "\<forall> p. kin p \<or> friendOfCountry p \<longrightarrow> owedService p"
  shows "owedService relative \<and> owedService ally"
  using assms by blast

lemma malachis_paternal_analogy_can_explain_why_the_term_for_filial_honor_is_also_applied_to_god:
  fixes namedByPiety :: "'r \<Rightarrow> bool"
    and parent god :: "'r"
  assumes "namedByPiety parent"
    "namedByPiety parent \<longrightarrow> namedByPiety god"
    "parent \<noteq> god"
  shows "\<exists> r s. namedByPiety r \<and> namedByPiety s \<and> r \<noteq> s"
  using assms by blast

lemma duties_of_mercy_can_be_called_pious_because_god_commands_and_accepts_them:
  fixes workOfMercy enjoinedByGod calledPious :: "'a \<Rightarrow> bool"
    and alms :: "'a"
  assumes "workOfMercy alms"
    "\<forall> a. workOfMercy a \<longrightarrow> enjoinedByGod a"
    "\<forall> a. workOfMercy a \<longrightarrow> enjoinedByGod a \<longrightarrow> calledPious a"
  shows "calledPious alms"
  using assms by blast

lemma the_priority_of_kinship_and_citizenship_depends_on_their_relation_to_ones_origins:
  fixes closerToOrigin preferredInPiety :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and kinship otherAssociation :: "'r"
  assumes "closerToOrigin kinship otherAssociation"
    "\<forall> r s. closerToOrigin r s \<longrightarrow> preferredInPiety r s"
  shows "preferredInPiety kinship otherAssociation"
  using assms by blast

lemma the_decalogues_use_of_honor_excludes_maintenance_only_if_honor_is_limited_to_outward_recognition:
  fixes commanded mereOutwardHonor :: "'a \<Rightarrow> bool"
    and maintenance :: "'a"
  assumes "\<forall> a. commanded a \<longrightarrow> mereOutwardHonor a"
    "\<not> mereOutwardHonor maintenance"
  shows "\<not> commanded maintenance"
  using assms by blast

lemma pauls_word_about_saving_for_parents_excludes_present_support_only_if_support_implies_long_term_provision:
  fixes mustHelpNow mustStoreUp :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "\<not> mustStoreUp child"
    "\<forall> p. mustHelpNow p \<longrightarrow> mustStoreUp p"
  shows "\<not> mustHelpNow child"
  using assms by blast

lemma shared_membership_within_the_scope_of_piety_does_not_yet_equalize_every_duty_of_support:
  fixes duePiety dueSupport :: "'p \<Rightarrow> bool"
    and needyParent independentCitizen :: "'p"
  assumes "duePiety needyParent \<and> duePiety independentCitizen"
    "dueSupport needyParent"
    "\<not> dueSupport independentCitizen"
  shows "\<not> (\<forall> p q. duePiety p \<longrightarrow> duePiety q \<longrightarrow> (dueSupport p \<longleftrightarrow> dueSupport q))"
  using assms by blast

lemma matthews_criticism_of_withholding_help_from_parents_provides_a_case_where_honor_includes_support:
  fixes supportsParent dueUnderHonor :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "supportsParent act"
    "dueUnderHonor act"
  shows "\<not> (\<forall> a. supportsParent a \<longrightarrow> \<not> dueUnderHonor a)"
  using assms by blast

lemma material_support_as_a_work_of_piety_can_fall_under_the_decalogues_command_of_honor:
  fixes expresses :: "'a \<Rightarrow> 'k \<Rightarrow> bool"
    and coveredByDecalogue :: "'k \<Rightarrow> bool"
    and support :: "'a"
    and piety :: "'k"
  assumes "expresses support piety"
    "coveredByDecalogue piety"
  shows "\<exists> k. expresses support k \<and> coveredByDecalogue k"
  by (rule the_appeal_to_piety_in_first_timothy_connects_alms_to_the_decalogue_by_an_including_precept[where piety=piety]) (use assms in auto)+

lemma present_need_can_bind_a_child_to_help_without_imposing_a_duty_to_store_up_for_the_parents_future:
  fixes mustHelpNow mustStoreUp :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "mustHelpNow child"
    "\<not> mustStoreUp child"
  shows "\<not> (\<forall> p. mustHelpNow p \<longrightarrow> mustStoreUp p)"
  using assms by blast

lemma duties_to_relatives_and_citizens_can_vary_with_relationship_and_ability:
  fixes withinPiety :: "'p \<Rightarrow> bool"
    and duty :: "'p \<Rightarrow> 'd"
    and parent other :: "'p"
  assumes "withinPiety parent"
    "withinPiety other"
    "duty parent \<noteq> duty other"
  shows "\<not> (\<forall> p q. withinPiety p \<longrightarrow> withinPiety q \<longrightarrow> duty p = duty q)"
  using assms by blast

end
