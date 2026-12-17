theory Aquinas_SupplementIntegrityInAppointmentAndService
  imports Aquinas_SupplementCompetenceAndMinisterialFitness
begin

lemma a_shortage_of_fully_qualified_assistants_would_excuse_an_unfit_promotion_only_under_a_numerical_needs_rule:
  fixes diocese :: "'e"
    and needsAssistants lacksEnoughFit mayPromoteUnfit :: "'e \<Rightarrow> bool"
  assumes "needsAssistants diocese"
      "lacksEnoughFit diocese"
      "(\<forall> x. needsAssistants x \<longrightarrow> lacksEnoughFit x \<longrightarrow> mayPromoteUnfit x)"
  shows "mayPromoteUnfit diocese"
  using assms by blast

lemma a_candidate_useful_for_temporal_administration_qualifies_for_sacred_office_only_if_that_usefulness_is_sufficient:
  fixes candidate :: "'e"
    and effectiveAdministrator fittedForOrdination :: "'e \<Rightarrow> bool"
  assumes "effectiveAdministrator candidate"
      "(\<forall> x. effectiveAdministrator x \<longrightarrow> fittedForOrdination x)"
  shows "fittedForOrdination candidate"
  using assms by blast

lemma a_failure_to_observe_universal_inquiry_tells_against_culpability_only_if_such_inquiry_would_necessarily_be_observed:
  fixes setting :: "'e"
    and bishopsAccountable maximumInquiryObserved :: "'e \<Rightarrow> bool"
  assumes "\<not> maximumInquiryObserved setting"
      "(\<forall> x. bishopsAccountable x \<longrightarrow> maximumInquiryObserved x)"
  shows "\<not> bishopsAccountable setting"
  using assms by blast

lemma the_case_of_eli_supports_the_graver_promotion_case_via_a_comparative_moral_principle:
  fixes neglect promotion :: "'e"
    and worse :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and grave :: "'e \<Rightarrow> bool"
  assumes "grave neglect"
      "worse promotion neglect"
      "(\<forall> x y. worse x y \<longrightarrow> grave y \<longrightarrow> grave x)"
  shows "grave promotion"
  using assms by blast

lemma the_argument_from_endangered_temporal_goods_to_endangered_spiritual_goods_requires_a_known_grave_risk:
  fixes promotion :: "'e"
    and exposesSpiritualGood graveFault :: "'e \<Rightarrow> bool"
  assumes "exposesSpiritualGood promotion"
      "(\<forall> x. exposesSpiritualGood x \<longrightarrow> graveFault x)"
  shows "graveFault promotion"
  using assms by blast

lemma a_sufficient_fitting_staff_can_be_smaller_than_the_current_staff:
  fixes needed sufficientStaff current :: "nat"
  assumes "needed \<le> sufficientStaff"
      "sufficientStaff < current"
  shows "needed < current \<and> \<not> current \<le> sufficientStaff"
  using assms by auto

lemma subordination_of_temporal_advantage_to_a_spiritual_end_rules_out_an_action_which_would_sacrifice_that_end:
  fixes promotion :: "'e"
    and bringsTemporalGain harmsSpiritualEnd justifiedByGain :: "'e \<Rightarrow> bool"
  assumes "bringsTemporalGain promotion"
      "harmsSpiritualEnd promotion"
      "(\<forall> x. justifiedByGain x \<longrightarrow> \<not> harmsSpiritualEnd x)"
  shows "bringsTemporalGain promotion \<and> \<not> justifiedByGain promotion"
  using assms by blast

lemma inquiry_proportionate_to_office_can_require_positive_testimony_beyond_absence_of_known_fault:
  fixes candidate :: "'e"
    and knownFault positivelyAttested authorizedAfterInquiry :: "'e \<Rightarrow> bool"
  assumes "\<not> knownFault candidate"
      "\<not> positivelyAttested candidate"
      "(\<forall> x. authorizedAfterInquiry x \<longrightarrow> positivelyAttested x)"
  shows "\<not> knownFault candidate \<and> \<not> authorizedAfterInquiry candidate"
  using assms by blast

lemma a_forced_choice_between_faulty_action_and_faulty_omission_requires_excluding_other_courses:
  fixes acts failsToAct incursFault :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. acts p \<or> failsToAct p)"
      "(\<forall> p. acts p \<longrightarrow> incursFault p)"
      "(\<forall> p. failsToAct p \<longrightarrow> incursFault p)"
  shows "(\<forall> p. incursFault p)"
  using assms by blast

lemma a_dispensation_would_relax_the_rule_only_if_this_kind_of_law_were_dispensable:
  fixes requirement :: "'e"
    and dispensable relaxed :: "'e \<Rightarrow> bool"
  assumes "dispensable requirement"
      "(\<forall> r. dispensable r \<longrightarrow> relaxed r)"
  shows "relaxed requirement"
  using assms by blast

lemma the_recipients_fault_follows_only_if_receiving_from_a_wrongdoing_minister_is_itself_participation_in_the_wrong:
  fixes recipient :: "'e"
    and receivesFromMinister sharesWrong graveFault :: "'e \<Rightarrow> bool"
  assumes "receivesFromMinister recipient"
      "(\<forall> x. receivesFromMinister x \<longrightarrow> sharesWrong x)"
      "(\<forall> x. sharesWrong x \<longrightarrow> graveFault x)"
  shows "graveFault recipient"
  using assms by blast

lemma counting_every_partial_act_separately_requires_a_one_to_one_mapping_from_actions_to_faults:
  fixes first second :: "'e"
    and faultOf :: "'e \<Rightarrow> 'f"
  assumes "first \<noteq> second"
      "(\<forall> x y. faultOf x = faultOf y \<longrightarrow> x = y)"
  shows "faultOf first \<noteq> faultOf second"
  using assms by blast

lemma the_dionysian_description_of_presumptuous_ministry_yields_the_moral_conclusion_under_the_articles_severity_rule:
  fixes actOfOffice :: "'e"
    and unworthyPerformance profanesSigns graveFault :: "'e \<Rightarrow> bool"
  assumes "unworthyPerformance actOfOffice"
      "(\<forall> x. unworthyPerformance x \<longrightarrow> profanesSigns x)"
      "(\<forall> x. profanesSigns x \<longrightarrow> graveFault x)"
  shows "graveFault actOfOffice"
  using assms by blast

lemma the_graver_case_of_exercising_an_office_includes_the_fitness_required_when_it_is_received:
  fixes seeks acts :: "'e"
    and graver :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and graveFault :: "'e \<Rightarrow> bool"
  assumes "graveFault seeks"
      "graver acts seeks"
      "(\<forall> x y. graver x y \<longrightarrow> graveFault y \<longrightarrow> graveFault x)"
  shows "graveFault acts"
  using assms by blast

lemma repentance_or_resignation_supplies_a_course_outside_the_two_faulty_alternatives:
  fixes repentance resignation :: "'e"
    and changesFault releasesDuty permissible :: "'e \<Rightarrow> bool"
  assumes "changesFault repentance \<and> permissible repentance"
      "releasesDuty resignation \<and> permissible resignation"
  shows "((\<exists> c. changesFault c \<and> permissible c)) \<and> ((\<exists> c. releasesDuty c \<and> permissible c))"
  using assms by blast

lemma the_rule_to_handle_holy_things_holily_is_outside_dispensation_on_the_stated_account_of_natural_law:
  fixes ruleOfReverence :: "'e"
    and naturalLaw canDispense :: "'e \<Rightarrow> bool"
  assumes "naturalLaw ruleOfReverence"
      "(\<forall> r. naturalLaw r \<longrightarrow> \<not> canDispense r)"
  shows "\<not> canDispense ruleOfReverence"
  using assms by blast

lemma a_duty_to_receive_from_a_recognized_minister_does_not_equate_to_permission_to_provoke_an_act_outside_necessity:
  fixes subject :: "'e"
    and obligedToReceive knowsFault emergency safeToInduce :: "'e \<Rightarrow> bool"
  assumes "obligedToReceive subject"
      "knowsFault subject"
      "\<not> emergency subject"
      "(\<forall> x. knowsFault x \<longrightarrow> safeToInduce x \<longrightarrow> emergency x)"
  shows "obligedToReceive subject \<and> \<not> safeToInduce subject"
  using assms by blast

lemma a_distinct_occasional_use_of_office_is_the_unit_of_the_authors_rule_for_repeated_fault:
  fixes first second :: "'e"
    and actsAsMinister inDisorder graveFault :: "'e \<Rightarrow> bool"
  assumes "first \<noteq> second"
      "actsAsMinister first \<and> actsAsMinister second"
      "inDisorder first \<and> inDisorder second"
      "(\<forall> x. actsAsMinister x \<longrightarrow> inDisorder x \<longrightarrow> graveFault x)"
  shows "(\<exists> x y. x \<noteq> y \<and> graveFault x \<and> graveFault y)"
  using assms by blast

end
