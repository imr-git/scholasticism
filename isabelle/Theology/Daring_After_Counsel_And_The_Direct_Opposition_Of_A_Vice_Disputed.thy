theory Daring_After_Counsel_And_The_Direct_Opposition_Of_A_Vice_Disputed
  imports A_Just_Persons_Fear_And_The_Two_Measures_Of_Fortitude_Disputed
begin

lemma gregorys_reading_of_the_horse_in_job_gives_an_example_of_daring_used_in_praise:
  fixes calledDaring praised vicious :: "'a \<Rightarrow> bool"
    and preaching :: "'a"
  assumes "calledDaring preaching \<and> praised preaching"
    "\<forall> a. praised a \<longrightarrow> \<not> vicious a"
  shows "\<not> (\<forall> a. calledDaring a \<longrightarrow> vicious a)"
  using assms by blast

lemma aristotles_praise_of_prompt_execution_depends_on_deliberation_preceding_the_act:
  fixes deliberated prompt commendable :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "deliberated deed"
    "prompt deed"
    "\<forall> a. deliberated a \<longrightarrow> prompt a \<longrightarrow> commendable a"
  shows "commendable deed"
  using assms by blast

lemma daring_can_derive_from_hope_for_a_good_without_being_identified_with_the_virtue_of_hope:
  fixes dares :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and approachesFor :: "'p \<Rightarrow> 'e \<Rightarrow> 'g \<Rightarrow> bool"
    and hopesFor :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'p"
    and adversity :: "'e"
  assumes "dares person adversity"
    "\<forall> p e. dares p e \<longrightarrow> (\<exists> g. approachesFor p e g)"
    "\<forall> p e g. approachesFor p e g \<longrightarrow> hopesFor p g"
  shows "\<exists> g. approachesFor person adversity g \<and> hopesFor person g"
  by (rule daring_derives_from_hope_of_overcoming[where dares=dares]) (use assms in auto)+

lemma sirachs_warning_about_the_rash_traveler_supports_a_vicious_instance_of_daring:
  fixes rashCompanion warnedAgainstForFault exhibitsVice :: "'p \<Rightarrow> bool"
    and traveler :: "'p"
  assumes "rashCompanion traveler \<and> warnedAgainstForFault traveler"
    "\<forall> p. warnedAgainstForFault p \<longrightarrow> exhibitsVice p"
  shows "\<exists> p. rashCompanion p \<and> exhibitsVice p"
  using assms by blast

lemma the_preachers_daring_can_be_measured_by_reason_and_therefore_fall_outside_rashness:
  fixes daring measured rash :: "'a \<Rightarrow> bool"
    and preaching :: "'a"
  assumes "daring preaching"
    "measured preaching"
    "\<forall> a. rash a \<longrightarrow> \<not> measured a"
  shows "\<exists> a. daring a \<and> \<not> rash a"
  by (rule a_measured_movement_of_daring_need_not_be_rashness[where response=preaching and measured=measured]) (use assms in auto)+

lemma speed_before_a_required_consideration_has_been_examined_is_precipitation_instead_of_prompt_execution:
  fixes needed examined :: "'a \<Rightarrow> 's \<Rightarrow> bool"
    and dulyCounselled :: "'a \<Rightarrow> bool"
    and act :: "'a"
    and step :: "'s"
  assumes "needed act step"
    "\<not> examined act step"
    "\<forall> a s. dulyCounselled a \<longrightarrow> needed a s \<longrightarrow> examined a s"
  shows "\<not> dulyCounselled act"
  by (rule skipping_a_required_consideration_is_a_direct_failure_of_due_counsel[where needed=needed and examined=examined and step=step]) (use assms in auto)+

lemma the_word_for_a_passion_can_also_designate_its_excess_without_identifying_the_passion_with_vice:
  fixes namedDaring excessive :: "'a \<Rightarrow> bool"
    and ordered rash :: "'a"
  assumes "namedDaring ordered \<and> \<not> excessive ordered"
    "namedDaring rash \<and> excessive rash"
  shows "(\<exists> a. namedDaring a \<and> excessive a) \<and> \<not> (\<forall> a. namedDaring a \<longrightarrow> excessive a)"
  using assms by blast

lemma presumption_as_a_cause_would_set_the_classification_of_rashness_only_if_cause_determined_species:
  fixes springsFromPresumption opposesHumilityAlone :: "'v \<Rightarrow> bool"
    and rashness :: "'v"
  assumes "springsFromPresumption rashness"
    "\<forall> v. springsFromPresumption v \<longrightarrow> opposesHumilityAlone v"
  shows "opposesHumilityAlone rashness"
  using assms by blast

lemma the_effect_of_harm_determines_the_classification_of_rashness_only_given_a_rule_that_classifies_by_effects:
  fixes producesHarm opposesJusticeAlone :: "'v \<Rightarrow> bool"
    and rashness :: "'v"
  assumes "producesHarm rashness"
    "\<forall> v. producesHarm v \<longrightarrow> opposesJusticeAlone v"
  shows "opposesJusticeAlone rashness"
  using assms by blast

lemma the_objection_from_an_unnamed_defect_requires_every_excess_to_have_a_separately_named_deficiency:
  fixes viciousExcess separateNameForDefect :: "'p \<Rightarrow> bool"
    and daring :: "'p"
  assumes "\<not> separateNameForDefect daring"
    "\<forall> p. viciousExcess p \<longrightarrow> separateNameForDefect p"
  shows "\<not> viciousExcess daring"
  using assms by blast

lemma aristotles_opposition_between_rashness_and_fortitude_follows_from_the_same_measure_of_daring:
  fixes excessive rightlyMeasured conformsToFortitude :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "excessive response"
    "\<forall> a. excessive a \<longrightarrow> \<not> rightlyMeasured a"
    "\<forall> a. conformsToFortitude a \<longrightarrow> rightlyMeasured a"
  shows "\<not> conformsToFortitude response"
  by (rule excessive_daring_opposes_the_measure_proper_to_fortitude[where excessiveDaring=excessive and rightlyModeratesDaring=rightlyMeasured]) (use assms in auto)+

lemma rashness_can_oppose_fortitude_directly_while_its_presumptuous_origin_is_opposed_to_humility:
  fixes disorderedDaring causedByPride directlyOpposesFortitude opposedToHumilityByCause :: "'v \<Rightarrow> bool"
    and rashness :: "'v"
  assumes "disorderedDaring rashness"
    "causedByPride rashness"
    "\<forall> v. disorderedDaring v \<longrightarrow> directlyOpposesFortitude v"
    "\<forall> v. causedByPride v \<longrightarrow> opposedToHumilityByCause v"
  shows "directlyOpposesFortitude rashness \<and> opposedToHumilityByCause rashness"
  by (rule a_direct_defect_in_a_virtues_matter_is_compatible_with_another_defect_in_its_causes[where defectiveInMatter=disorderedDaring and causedByPride=causedByPride]) (use assms in auto)+

lemma an_injurious_effect_can_coexist_with_a_distinct_formal_defect_in_daring_itself:
  fixes exceedsDaring harmsAnother againstFortitude :: "'a \<Rightarrow> bool"
    and rashAct :: "'a"
  assumes "exceedsDaring rashAct"
    "harmsAnother rashAct"
    "\<forall> a. exceedsDaring a \<longrightarrow> againstFortitude a"
  shows "againstFortitude rashAct \<and> harmsAnother rashAct"
  using assms by blast

lemma rash_anticipation_and_fear_on_the_actual_occasion_can_belong_to_one_person_at_different_times:
  fixes anticipatesRashly fearsWhenPresent :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "anticipatesRashly person"
    "fearsWhenPresent person"
  shows "\<not> (\<forall> p. anticipatesRashly p \<longrightarrow> \<not> fearsWhenPresent p)"
  using assms by blast

end
