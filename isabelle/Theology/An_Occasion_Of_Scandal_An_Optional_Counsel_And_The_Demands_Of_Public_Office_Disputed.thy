theory An_Occasion_Of_Scandal_An_Optional_Counsel_And_The_Demands_Of_Public_Office_Disputed
  imports Sobriety_Of_Judgment_And_The_Object_That_Can_Impede_The_Exercise_Of_Reason_Disputed
begin

lemma a_particular_renunciation_for_the_sake_of_wisdom_is_insufficient_to_establish_a_prohibition_for_everyone:
  fixes hasRequiredWisdom abstainsEntirely :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. hasRequiredWisdom p"
    "\<forall> p. hasRequiredWisdom p \<longrightarrow> abstainsEntirely p"
  shows "\<forall> p. abstainsEntirely p"
  using assms by blast

lemma pauls_case_of_a_brothers_stumbling_requires_an_occasion_specific_to_the_act_and_its_setting:
  fixes givesOccasion actualFall :: "'a \<Rightarrow> bool"
    and occasion :: "'a"
  assumes "givesOccasion occasion"
    "\<not> actualFall occasion"
  shows "\<not> (\<forall> a. givesOccasion a \<longrightarrow> actualFall a)"
  by (rule a_stumbling_block_provides_an_occasion_without_necessitating_a_fall[where incident=occasion and providesOccasion=givesOccasion and actualFall=actualFall]) (use assms in auto)+

lemma jeromes_return_to_the_beginning_excludes_a_postdiluvian_permission_only_if_every_such_permission_is_thereby_revoked:
  fixes permittedAfterFlood licit :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "permittedAfterFlood practice"
    "\<forall> a. permittedAfterFlood a \<longrightarrow> \<not> licit a"
  shows "\<not> licit practice"
  using assms by blast

lemma the_permission_to_timothy_excludes_a_universal_moral_prohibition_of_every_use:
  fixes useOfWine permitted :: "'a \<Rightarrow> bool"
    and timothysCase :: "'a"
  assumes "useOfWine timothysCase \<and> permitted timothysCase"
  shows "\<not> (\<forall> a. useOfWine a \<longrightarrow> \<not> permitted a)"
  using assms by blast

lemma a_condition_for_the_perfection_of_contemplation_in_a_given_person_is_not_automatically_a_condition_of_ordinary_wisdom_in_all:
  fixes ordinaryWisdom higherPerfection abstains :: "'p \<Rightarrow> bool"
    and first other :: "'p"
  assumes "ordinaryWisdom first \<and> \<not> abstains first"
    "higherPerfection other \<longrightarrow> abstains other"
  shows "(higherPerfection other \<longrightarrow> abstains other) \<and> \<not> (\<forall> p. ordinaryWisdom p \<longrightarrow> abstains p)"
  using assms by blast

lemma the_qualifying_clause_in_romans_fourteen_restricts_the_duty_to_avoid_occasioning_a_stumbling_block:
  fixes outwardUse occasionsFall toBeAvoided :: "'a \<Rightarrow> bool"
    and publicCase otherCase :: "'a"
  assumes "\<forall> a. outwardUse a \<longrightarrow> occasionsFall a \<longrightarrow> toBeAvoided a"
    "outwardUse publicCase \<and> occasionsFall publicCase"
    "outwardUse otherCase \<and> \<not> occasionsFall otherCase"
  shows "toBeAvoided publicCase \<and> (\<exists> a. outwardUse a \<and> \<not> occasionsFall a)"
  using assms by blast

lemma a_renunciation_that_removes_an_impediment_to_perfection_can_be_a_counsel_without_a_universal_prohibition:
  fixes furthersPerfection universallyRequired counsel :: "'a \<Rightarrow> bool"
    and renunciation :: "'a"
  assumes "furthersPerfection renunciation"
    "\<not> universallyRequired renunciation"
    "\<forall> a. furthersPerfection a \<longrightarrow> \<not> universallyRequired a \<longrightarrow> counsel a"
  shows "counsel renunciation \<and> \<not> universallyRequired renunciation"
  by (rule evangelical_counsel_respects_the_distinction_from_necessity[where renunciation=renunciation and expedites=furthersPerfection and obligatory=universallyRequired and counsel=counsel]) (use assms in auto)+

lemma tituss_address_to_elders_and_the_honor_in_leviticus_establish_a_particular_audience_without_making_rank_the_only_ground_of_the_admonition:
  fixes honored admonished :: "'p \<Rightarrow> bool"
    and elder :: "'p"
  assumes "honored elder"
    "admonished elder"
  shows "\<exists> p. honored p \<and> admonished p"
  using assms by blast

lemma first_timothys_episcopal_qualification_can_be_explained_by_the_judgment_the_office_requires:
  fixes office needsClarity reasonForSobriety :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "office bishop"
    "\<forall> p. office p \<longrightarrow> needsClarity p"
    "\<forall> p. needsClarity p \<longrightarrow> reasonForSobriety p"
  shows "reasonForSobriety bishop"
  by (rule an_office_requiring_clear_judgment_gives_a_distinct_reason_for_sobriety[where officeholder=bishop and responsibleForJudgment=office and needsClarity=needsClarity and particularReasonForSobriety=reasonForSobriety]) (use assms in auto)+

lemma the_contrast_of_a_ruler_and_the_distressed_in_proverbs_provides_a_role_based_reason_for_preserving_public_judgment:
  fixes accountableForJustice needsJudgment reasonForSobriety :: "'p \<Rightarrow> bool"
    and ruler :: "'p"
  assumes "accountableForJustice ruler"
    "\<forall> p. accountableForJustice p \<longrightarrow> needsJudgment p"
    "\<forall> p. needsJudgment p \<longrightarrow> reasonForSobriety p"
  shows "reasonForSobriety ruler"
  by (rule an_office_requiring_clear_judgment_gives_a_distinct_reason_for_sobriety[where officeholder=ruler and responsibleForJudgment=accountableForJustice and needsClarity=needsJudgment and particularReasonForSobriety=reasonForSobriety]) (use assms in auto)+

lemma addressing_other_groups_in_the_epistles_refutes_a_claim_that_all_such_admonitions_were_restricted_to_superior_officeholders:
  fixes addressed officeholder :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "addressed recipient"
    "\<not> officeholder recipient"
  shows "\<not> (\<forall> p. addressed p \<longrightarrow> officeholder p)"
  using assms by blast

end
