theory Aquinas_SupplementConfessionForm
  imports Aquinas_SupplementConfessionIntegrity
begin

lemma transmission_of_information_would_suffice_if_manifestation_were_the_sole_condition:
  fixes writing :: "'e"
    and conveysConscience adequateSacramentalMode :: "'e \<Rightarrow> bool"
  assumes "conveysConscience writing"
      "(\<forall> m. conveysConscience m \<longrightarrow> adequateSacramentalMode m)"
  shows "adequateSacramentalMode writing"
  using assms by blast

lemma a_case_requiring_an_interpreter_defeats_an_unconditional_personal_voice_requirement:
  fixes foreignSpeaker :: "'e"
    and canBeUnderstoodUnaided canDiscloseThroughInterpreter :: "'e \<Rightarrow> bool"
  assumes "\<not> canBeUnderstoodUnaided foreignSpeaker"
      "canDiscloseThroughInterpreter foreignSpeaker"
  shows "\<not> ((\<forall> x. canDiscloseThroughInterpreter x \<longrightarrow> canBeUnderstoodUnaided x))"
  using assms by blast

lemma absence_of_the_ordinary_priest_would_make_writing_necessary_only_if_that_addressee_had_absolute_priority:
  fixes caseOfAbsence :: "'e"
    and ordinaryAbsent canWrite mustWrite :: "'e \<Rightarrow> bool"
  assumes "ordinaryAbsent caseOfAbsence"
      "canWrite caseOfAbsence"
      "(\<forall> x. ordinaryAbsent x \<longrightarrow> canWrite x \<longrightarrow> mustWrite x)"
  shows "mustWrite caseOfAbsence"
  using assms by blast

lemma an_analogy_with_oral_profession_of_faith_needs_a_common_rule_for_the_normal_mode:
  fixes faith penance :: "'e"
    and usualOralMode :: "'e \<Rightarrow> bool"
  assumes "usualOralMode faith"
      "usualOralMode faith \<longrightarrow> usualOralMode penance"
  shows "usualOralMode penance"
  using assms by blast

lemma a_personal_penitential_act_corresponds_to_the_personal_agency_of_the_prior_fault:
  fixes penitent :: "'e"
    and fault :: "'f"
    and personallyCommitted mustPersonallyRepent shouldPersonallyConfess :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "personallyCommitted penitent fault"
      "(\<forall> x y. personallyCommitted x y \<longrightarrow> mustPersonallyRepent x y)"
      "(\<forall> x y. mustPersonallyRepent x y \<longrightarrow> shouldPersonallyConfess x y)"
  shows "shouldPersonallyConfess penitent fault"
  using assms by blast

lemma enough_to_communicate_is_a_weaker_condition_than_enough_to_fulfil_the_appointed_sign:
  fixes substitute :: "'e"
    and communicates hasAppointedForm adequateAsRite :: "'e \<Rightarrow> bool"
  assumes "communicates substitute"
      "\<not> hasAppointedForm substitute"
      "(\<forall> x. adequateAsRite x \<longrightarrow> hasAppointedForm x)"
  shows "communicates substitute \<and> \<not> adequateAsRite substitute"
  using assms by blast

lemma an_alternative_mode_can_satisfy_a_personal_obligation_when_unaided_speech_is_impossible:
  fixes penitent :: "'e"
    and canSpeakUnaided canUseSigns permittedAlternative :: "'e \<Rightarrow> bool"
  assumes "\<not> canSpeakUnaided penitent"
      "canUseSigns penitent"
      "(\<forall> x. \<not> canSpeakUnaided x \<longrightarrow> canUseSigns x \<longrightarrow> permittedAlternative x)"
  shows "permittedAlternative penitent"
  using assms by blast

lemma absence_of_the_ordinary_minister_does_not_imply_a_requirement_to_send_a_letter:
  fixes emergency :: "'e"
    and ordinaryAbsent mayDiscloseLocally mustWrite :: "'e \<Rightarrow> bool"
  assumes "ordinaryAbsent emergency"
      "mayDiscloseLocally emergency"
      "(\<forall> x. mayDiscloseLocally x \<longrightarrow> \<not> mustWrite x)"
  shows "ordinaryAbsent emergency \<and> \<not> mustWrite emergency"
  using assms by blast

lemma the_objection_from_distinct_virtues_depends_on_excluding_shared_conditions_of_action:
  fixes firmness :: "'e"
    and fortitude penance :: "'f"
    and properTo qualifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "properTo firmness fortitude"
      "fortitude \<noteq> penance"
      "(\<forall> x y z. properTo x y \<longrightarrow> y \<noteq> z \<longrightarrow> \<not> qualifies x z)"
  shows "\<not> qualifies firmness penance"
  using assms by blast

lemma purity_and_simplicity_would_be_redundant_if_they_excluded_exactly_the_same_defect:
  fixes pure simple freeOfMixture :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. pure x \<longleftrightarrow> freeOfMixture x)"
      "(\<forall> x. simple x \<longleftrightarrow> freeOfMixture x)"
  shows "(\<forall> x. pure x \<longleftrightarrow> simple x)"
  using assms by blast

lemma one_time_sufficiency_defeats_frequency_as_a_necessary_condition:
  fixes singleConfession :: "'e"
    and sufficient repeated :: "'e \<Rightarrow> bool"
  assumes "sufficient singleConfession"
      "\<not> repeated singleConfession"
  shows "\<not> ((\<forall> x. sufficient x \<longrightarrow> repeated x))"
  using assms by blast

lemma a_public_satisfaction_would_require_a_public_confession_only_if_the_modes_must_match:
  fixes caseOfPenance :: "'e"
    and publicSatisfaction publicConfession :: "'e \<Rightarrow> bool"
  assumes "publicSatisfaction caseOfPenance"
      "(\<forall> x. publicSatisfaction x \<longrightarrow> publicConfession x)"
  shows "publicConfession caseOfPenance"
  using assms by blast

lemma involuntary_tears_could_not_be_an_unconditional_requirement_under_the_ability_principle:
  fixes penitent :: "'e"
    and canProduceBodilyTears mustProduceBodilyTears :: "'e \<Rightarrow> bool"
  assumes "\<not> canProduceBodilyTears penitent"
      "(\<forall> x. mustProduceBodilyTears x \<longrightarrow> canProduceBodilyTears x)"
  shows "\<not> mustProduceBodilyTears penitent"
  using assms by blast

lemma a_condition_primarily_belonging_to_one_virtue_can_be_present_in_another_virtues_act:
  fixes first second :: "'e"
    and quality :: "'f"
    and primarilyHas sharesByParticipation :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "primarilyHas first quality"
      "sharesByParticipation second quality"
      "first \<noteq> second"
  shows "(\<exists> x y. x \<noteq> y \<and> primarilyHas x quality \<and> sharesByParticipation y quality)"
  using assms by blast

lemma a_right_intention_and_the_omission_of_irrelevant_matter_exclude_different_defects:
  fixes account :: "'e"
    and rightIntention addsIrrelevantMatter :: "'e \<Rightarrow> bool"
  assumes "rightIntention account"
      "addsIrrelevantMatter account"
  shows "\<not> ((\<forall> x. rightIntention x \<longrightarrow> \<not> addsIrrelevantMatter x))"
  using assms by blast

lemma a_feature_that_improves_confession_need_not_be_a_condition_of_its_validity:
  fixes firstConfession :: "'e"
    and succeeds frequent :: "'e \<Rightarrow> bool"
  assumes "succeeds firstConfession"
      "\<not> frequent firstConfession"
  shows "(\<exists> x. succeeds x \<and> \<not> frequent x)"
  using assms by blast

lemma the_public_performance_of_a_work_does_not_determine_the_historical_fault_for_which_it_was_imposed:
  fixes first second :: "'e"
    and visibleWork :: "'e \<Rightarrow> 'f"
    and underlyingFault :: "'e \<Rightarrow> nat"
  assumes "visibleWork first = visibleWork second"
      "underlyingFault first \<noteq> underlyingFault second"
  shows "\<not> ((\<forall> x y. visibleWork x = visibleWork y \<longrightarrow> underlyingFault x = underlyingFault y))"
  using assms by blast

lemma interior_sorrow_can_satisfy_the_poetic_condition_without_a_physical_expression:
  fixes penitent :: "'e"
    and mournsInMind bodilyTears :: "'e \<Rightarrow> bool"
  assumes "mournsInMind penitent"
      "\<not> bodilyTears penitent"
  shows "(\<exists> x. mournsInMind x \<and> \<not> bodilyTears x)"
  using assms by blast

end
