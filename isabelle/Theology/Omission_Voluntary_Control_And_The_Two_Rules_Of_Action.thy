theory Omission_Voluntary_Control_And_The_Two_Rules_Of_Action
  imports Lombard_First_Evil_And_Privation_Arguments Habit_Act_And_The_Loss_Of_An_Infused_Virtue
begin

lemma the_inference_from_merit_to_omission_requires_a_symmetry_about_positive_action:
  fixes meritorious sinful positive :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. meritorious c \<longrightarrow> positive c"
    "(\<forall> c. meritorious c \<longrightarrow> positive c) \<longrightarrow> (\<forall> c. sinful c \<longrightarrow> positive c)"
  shows "\<forall> c. sinful c \<longrightarrow> positive c"
  using assms by blast

lemma a_due_good_can_be_missing_without_the_positive_performance_required_for_merit:
  fixes omission :: "'c"
    and duty voluntary performs meritorious culpable :: "'c \<Rightarrow> bool"
  assumes "duty omission \<and> voluntary omission \<and> \<not> performs omission"
    "\<forall> c. duty c \<longrightarrow> voluntary c \<longrightarrow> \<not> performs c \<longrightarrow> culpable c"
    "\<forall> c. meritorious c \<longrightarrow> performs c"
  shows "(culpable omission \<and> \<not> meritorious omission) \<and> \<not> (\<forall> c. culpable c \<longrightarrow> performs c)"
  using assms by blast

lemma augustines_requirement_of_voluntariness_gives_a_current_act_of_willing_only_if_voluntary_has_that_restricted_meaning:
  fixes fault :: "'c"
    and sinful voluntary currentVolition :: "'c \<Rightarrow> bool"
  assumes "sinful fault"
    "\<forall> c. sinful c \<longrightarrow> voluntary c"
    "\<forall> c. voluntary c \<longrightarrow> currentVolition c"
  shows "voluntary fault \<and> currentVolition fault"
  using assms by blast

lemma the_power_to_will_or_to_refrain_supplies_a_sense_of_voluntary_without_a_present_positive_volition:
  fixes occasion :: "'c"
    and canWill canRefrain presentlyWills voluntary :: "'c \<Rightarrow> bool"
  assumes "canWill occasion \<and> canRefrain occasion"
    "\<not> presentlyWills occasion"
    "\<forall> c. canWill c \<longrightarrow> canRefrain c \<longrightarrow> voluntary c"
  shows "(voluntary occasion \<and> \<not> presentlyWills occasion) \<and> \<not> (\<forall> c. voluntary c \<longrightarrow> presentlyWills c)"
  using assms by blast

lemma treating_every_moment_of_nonperformance_as_the_moment_when_a_duty_is_due_would_make_nonperformance_a_continuous_fault:
  fixes absent culpable :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. absent t"
    "\<forall> t. absent t \<longrightarrow> culpable t"
  shows "\<forall> t. culpable t"
  using assms by blast

lemma an_affirmative_precept_can_bind_throughout_while_requiring_performance_only_at_a_particular_time:
  fixes dueTime otherTime :: "'t"
    and preceptBinds dueNow omitted culpable :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. preceptBinds t"
    "dueNow dueTime \<and> \<not> dueNow otherTime"
    "omitted dueTime \<and> omitted otherTime"
    "\<forall> t. omitted t \<longrightarrow> (culpable t \<longleftrightarrow> dueNow t)"
  shows "(preceptBinds dueTime \<and> culpable dueTime) \<and> preceptBinds otherTime \<and> \<not> culpable otherTime"
  using assms by blast

lemma james_case_of_knowing_the_good_and_not_doing_it_supplies_a_form_of_culpable_nonperformance:
  fixes occasion :: "'c"
    and knowsGood doesGood culpable :: "'c \<Rightarrow> bool"
  assumes "knowsGood occasion \<and> \<not> doesGood occasion"
    "\<forall> c. knowsGood c \<longrightarrow> \<not> doesGood c \<longrightarrow> culpable c"
  shows "\<exists> c. \<not> doesGood c \<and> culpable c"
  using assms by blast

lemma the_reported_contempt_account_explains_one_failure_to_attend_while_nonperformance_alone_does_not_distinguish_refusal_from_illness:
  fixes refusing sick :: "'p"
    and attends contempt outsideControl culpable :: "'p \<Rightarrow> bool"
  assumes "\<not> attends refusing"
    "contempt refusing"
    "\<not> attends sick"
    "\<not> contempt sick"
    "outsideControl sick"
    "\<forall> p. outsideControl p \<longrightarrow> \<not> culpable p"
    "\<forall> p. \<not> attends p \<longrightarrow> contempt p \<longrightarrow> culpable p"
  shows "((\<exists> p. \<not> attends p \<and> contempt p) \<and> \<not> (\<forall> p. \<not> attends p \<longrightarrow> contempt p)) \<and> culpable refusing \<and> \<not> culpable sick"
proof -
  note master = a_negative_description_of_omission_can_signify_a_real_culpable_choice[where refusing=refusing and hindered=sick and doesDuty=attends and contempt=contempt, OF assms(1-4)]
  from master assms(1,2,5-7) show ?thesis by blast
qed

lemma the_positive_reading_of_word_deed_and_desire_would_leave_out_the_case_of_omission:
  fixes omission :: "'c"
    and sinful positive withinDefinition :: "'c \<Rightarrow> bool"
  assumes "sinful omission \<and> \<not> positive omission"
    "\<forall> c. withinDefinition c \<longrightarrow> positive c"
  shows "sinful omission \<and> \<not> (\<forall> c. sinful c \<longrightarrow> withinDefinition c)"
  using assms by blast

lemma affirmation_and_negation_can_share_a_genus_without_having_the_same_truth_value:
  fixes performedCase omittedCase :: "'d"
    and genusOf :: "'d \<Rightarrow> 'g"
    and performed :: "'d \<Rightarrow> bool"
  assumes "genusOf performedCase = genusOf omittedCase"
    "performed performedCase \<and> \<not> performed omittedCase"
  shows "(genusOf performedCase = genusOf omittedCase \<and> performedCase \<noteq> omittedCase) \<and> \<not> (\<forall> x y. genusOf x = genusOf y \<longrightarrow> (performed x \<longleftrightarrow> performed y))"
  using assms by metis

lemma a_definition_at_the_level_of_volition_would_seem_sufficient_if_every_other_component_of_fault_reduced_to_the_first_cause:
  fixes fault :: "'a"
    and willed coveredByDesire fullyDescribed :: "'a \<Rightarrow> bool"
  assumes "willed fault"
    "\<forall> a. willed a \<longrightarrow> coveredByDesire a"
    "\<forall> a. coveredByDesire a \<longrightarrow> fullyDescribed a"
  shows "fullyDescribed fault"
  using assms by blast

lemma the_wills_causality_does_not_remove_the_outward_act_from_what_can_be_worked_or_said_wrongly:
  fixes utterance :: "'a"
    and commanded outward disordered constituent :: "'a \<Rightarrow> bool"
  assumes "commanded utterance \<and> outward utterance \<and> disordered utterance"
    "\<forall> a. commanded a \<longrightarrow> outward a \<longrightarrow> disordered a \<longrightarrow> constituent a"
  shows "(commanded utterance \<and> constituent utterance) \<and> outward utterance"
  using assms by blast

lemma defining_fault_by_turning_from_the_end_would_expose_a_gap_if_contrariety_to_law_were_silent_about_the_end:
  fixes fault :: "'a"
    and abandonsEnd lawfulSpecification :: "'a \<Rightarrow> bool"
  assumes "abandonsEnd fault"
    "\<forall> a. lawfulSpecification a \<longrightarrow> \<not> abandonsEnd a"
  shows "\<not> lawfulSpecification fault"
  using assms by blast

lemma the_eternal_laws_ordering_of_end_and_means_can_cover_both_aversion_from_the_end_and_other_disorders:
  fixes abandonsEnd disordersMeans againstLaw :: "'a \<Rightarrow> bool"
    and a b :: "'a"
  assumes "abandonsEnd a"
    "disordersMeans b"
    "\<forall> x. abandonsEnd x \<longrightarrow> againstLaw x"
    "\<forall> x. disordersMeans x \<longrightarrow> againstLaw x"
  shows "againstLaw a \<and> againstLaw b"
  using assms by blast

lemma a_fault_that_is_prohibited_because_already_bad_tests_the_interpretation_that_every_fault_is_made_bad_by_a_positive_enactment:
  fixes wrong :: "'a"
    and alreadyBad madeBadByStatute :: "'a \<Rightarrow> bool"
  assumes "alreadyBad wrong \<and> \<not> madeBadByStatute wrong"
  shows "\<not> (\<forall> a. alreadyBad a \<longrightarrow> madeBadByStatute a)"
  using assms by blast

lemma an_act_antagonistic_to_natural_right_can_be_prior_to_its_prohibition_in_positive_law:
  fixes act :: "'a"
    and disordered againstNaturalRight againstEternalRule madeBadByStatute :: "'a \<Rightarrow> bool"
  assumes "disordered act \<and> \<not> madeBadByStatute act"
    "\<forall> a. disordered a \<longrightarrow> againstNaturalRight a"
    "\<forall> a. againstNaturalRight a \<longrightarrow> againstEternalRule a"
  shows "(againstNaturalRight act \<and> againstEternalRule act) \<and> \<not> madeBadByStatute act"
  using assms by blast

lemma the_proximate_rule_of_human_reason_would_exhaust_the_definition_only_if_every_relevant_standard_were_proximate:
  fixes reason :: "'r"
    and proximate belongsInDefinition :: "'r \<Rightarrow> bool"
  assumes "proximate reason"
    "\<forall> r. proximate r \<longrightarrow> belongsInDefinition r"
  shows "belongsInDefinition reason"
  using assms by blast

lemma a_theological_rule_with_a_revealed_object_can_go_beyond_the_reach_of_unaided_moral_reason:
  fixes common revealed :: "'a"
    and inRationalScope inTheologicalScope :: "'a \<Rightarrow> bool"
  assumes "inRationalScope common \<and> inTheologicalScope common"
    "inTheologicalScope revealed \<and> \<not> inRationalScope revealed"
  shows "(inRationalScope common \<and> inTheologicalScope common) \<and> \<not> (\<forall> a. inTheologicalScope a \<longrightarrow> inRationalScope a)"
  using assms by blast

lemma the_substance_of_the_voluntary_act_and_its_failure_of_due_measure_distinguish_the_material_and_formal_descriptions_of_fault:
  fixes deed :: "'a"
    and human againstLaw disordered sinful :: "'a \<Rightarrow> bool"
  assumes "human deed"
    "againstLaw deed"
    "\<forall> a. againstLaw a \<longrightarrow> disordered a"
    "\<forall> a. human a \<longrightarrow> disordered a \<longrightarrow> sinful a"
  shows "(human deed \<and> disordered deed) \<and> sinful deed"
proof -
  note sin = formal_and_material_conditions_of_sin[where a=deed and human=human and contraryToLaw=againstLaw and disordered=disordered and sin=sinful, OF assms]
  from sin assms(1-3) show ?thesis by blast
qed

end
