theory Aquinas_SupplementScopeOfBenefit
  imports Aquinas_SupplementGeometryOfRemission
begin

lemma the_possibility_of_help_from_another_in_original_sin_does_not_decide_the_time_in_which_the_source_allows_that_help:
  fixes early afterDeath :: "'e"
    and openToFirstGrace :: "'e \<Rightarrow> bool"
  assumes "openToFirstGrace early \<and> \<not> openToFirstGrace afterDeath"
  shows "early \<noteq> afterDeath"
  using assms by auto

lemma being_outside_the_extreme_category_of_evil_is_insufficient_if_the_quoted_class_is_further_restricted_to_the_baptized:
  fixes child :: "'e"
    and extreme baptized :: "'e \<Rightarrow> bool"
  assumes "\<not> extreme child \<and> \<not> baptized child"
  shows "\<not> ((\<forall> x. \<not> extreme x \<longrightarrow> (\<not> extreme x \<and> baptized x)))"
  using assms by blast

lemma the_absence_of_the_stated_requisite_excludes_a_benefit_under_the_augustinian_rule_cited_in_the_contrary:
  fixes child :: "'e"
    and departedWithFaithAndCharity canBenefit :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. canBenefit p \<longrightarrow> departedWithFaithAndCharity p)"
      "\<not> departedWithFaithAndCharity child"
  shows "\<not> canBenefit child"
  using assms by blast

lemma the_earlier_departed_case_excludes_the_proposed_help_if_it_would_require_an_acquisition_of_essential_status:
 assumes "help \<longrightarrow> available_from_another route EssentialStatus DepartedPhase"
 shows "\<not> help"
 using assms the_departed_case_in_the_previous_classification_allows_incidental_help_and_closes_both_routes_to_a_new_essential_status by blast

lemma the_response_to_an_inherited_impediment_during_life_does_not_establish_postmortem_acquisition_of_first_grace:
  fixes life afterDeath :: "'e"
    and helpAgainstOriginal possibleFirstGrace :: "'e \<Rightarrow> bool"
  assumes "helpAgainstOriginal life"
      "\<not> possibleFirstGrace afterDeath"
      "helpAgainstOriginal afterDeath \<longrightarrow> possibleFirstGrace afterDeath"
  shows "helpAgainstOriginal life \<and> \<not> helpAgainstOriginal afterDeath"
  using assms by blast

lemma a_sentence_quantifying_over_all_baptized_persons_has_no_instance_at_an_unbaptized_person_without_an_additional_rule:
  fixes child :: "'e"
    and baptized intermediate :: "'e \<Rightarrow> bool"
  assumes "\<not> baptized child"
      "intermediate child"
  shows "intermediate child \<and> \<not> (baptized child \<and> intermediate child)"
  using assms by blast

lemma language_about_the_glory_of_the_saints_does_not_fix_the_subject_in_whom_an_increase_occurs:
  fixes saints worshippers :: "'e"
    and increasesIn :: "'e \<Rightarrow> bool"
  assumes "increasesIn worshippers \<and> \<not> increasesIn saints"
  shows "worshippers \<noteq> saints"
  using assms by auto

lemma sacramental_signification_cannot_entail_modification_of_every_thing_signified_if_christ_is_signified_without_being_modified:
  fixes christ :: "'e"
    and signified modifiedBySacrament :: "'e \<Rightarrow> bool"
  assumes "signified christ \<and> \<not> modifiedBySacrament christ"
  shows "\<not> ((\<forall> x. signified x \<longrightarrow> modifiedBySacrament x))"
  using assms by blast

lemma more_events_over_which_one_rejoices_need_not_imply_a_greater_intensity_of_joy:
  fixes earlierCount laterCount earlierIntensity laterIntensity :: "nat"
  assumes "earlierCount < laterCount"
      "earlierIntensity = laterIntensity"
  shows "earlierCount < laterCount \<and> \<not> earlierIntensity < laterIntensity"
  using assms by arith

lemma an_attribution_of_added_reward_requires_identifying_whose_act_supplies_its_ground:
  fixes donor deceased :: "'e"
    and gainsFromOwnCharity :: "'e \<Rightarrow> bool"
  assumes "gainsFromOwnCharity donor"
      "donor \<noteq> deceased"
  shows "(\<exists> p. p \<noteq> deceased \<and> gainsFromOwnCharity p)"
  using assms by blast

lemma praying_through_a_martyrs_intercession_is_distinct_from_praying_to_supply_a_need_in_the_martyr:
  fixes martyr :: "'e"
    and intercedes isNeedyBeneficiary :: "'e \<Rightarrow> bool"
  assumes "intercedes martyr \<and> \<not> isNeedyBeneficiary martyr"
  shows "\<not> ((\<forall> s. intercedes s \<longrightarrow> isNeedyBeneficiary s))"
  using assms by blast

lemma remedial_help_requires_a_deficiency_and_hence_does_not_apply_to_the_blessed_under_the_sources_perfection_premise:
  fixes saint :: "'e"
    and lacksGood needsRemedy :: "'e \<Rightarrow> bool"
  assumes "(\<forall> s. needsRemedy s \<longrightarrow> lacksGood s)"
      "\<not> lacksGood saint"
  shows "\<not> needsRemedy saint"
  using assms by blast

lemma if_suffrage_would_remedy_a_particular_deficiency_then_absence_of_every_such_deficiency_excludes_that_kind_of_help:
  fixes saint :: "'e"
    and assisted :: "'e \<Rightarrow> bool"
    and lacks :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> s. assisted s \<longrightarrow> (\<exists> g. lacks s g))"
      "(\<forall> g. \<not> lacks saint g)"
  shows "\<not> assisted saint"
  using assms by blast

lemma public_celebration_of_glory_can_benefit_the_worshippers_while_leaving_its_objects_intrinsic_glory_unchanged:
  fixes before after :: "'e"
    and publicCelebration intrinsicGlory :: "'e \<Rightarrow> nat"
  assumes "publicCelebration before < publicCelebration after"
      "intrinsicGlory before = intrinsicGlory after"
  shows "publicCelebration before < publicCelebration after \<and> intrinsicGlory before = intrinsicGlory after"
  using assms by blast

lemma the_recipient_can_be_changed_by_a_sacrament_that_signifies_another_person_without_changing_that_person:
  fixes christ recipient :: "'e"
    and signified receivesEffect :: "'e \<Rightarrow> bool"
  assumes "signified christ \<and> \<not> receivesEffect christ"
      "receivesEffect recipient"
  shows "recipient \<noteq> christ \<and> signified christ"
  using assms by auto

lemma an_additional_object_of_joy_can_expand_its_range_while_the_common_formal_ground_fixes_its_measure:
  fixes before after newGood :: "'e"
    and enjoyed :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and formalGround :: "'e \<Rightarrow> nat"
    and intensity :: "nat \<Rightarrow> nat"
  assumes "\<not> enjoyed before newGood \<and> enjoyed after newGood"
      "formalGround before = formalGround after"
  shows "(\<not> enjoyed before newGood \<and> enjoyed after newGood) \<and> intensity (formalGround before) = intensity (formalGround after)"
  using assms by simp

lemma a_disposition_made_while_living_can_ground_a_later_attribution_of_reward_to_the_departed:
  fixes orderInLife offeringLater :: "nat"
    and wasOwnAct :: "bool"
  assumes "orderInLife < offeringLater"
      "wasOwnAct"
  shows "orderInLife \<noteq> offeringLater \<and> wasOwnAct"
  using assms by auto

end
