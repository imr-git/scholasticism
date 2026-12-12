theory Delight_In_The_Thought_And_Delight_In_The_Act_Thought_Of
  imports The_Last_Practical_Judgment_And_Its_Authority
begin

lemma an_inability_to_depart_from_the_eternal_rule_would_exclude_mortal_fault_only_if_lower_reason_had_no_relation_of_subjection_to_that_rule:
  fixes lower :: "'p"
    and consults departs capableMortal :: "'p \<Rightarrow> bool"
  assumes "\<not> consults lower"
    "\<forall> p. departs p \<longrightarrow> consults p"
    "\<forall> p. capableMortal p \<longrightarrow> departs p"
  shows "\<not> capableMortal lower"
  using assms by blast

lemma being_measured_by_an_eternal_rule_is_a_relation_distinct_from_using_that_rule_to_judge_another_power:
  fixes lower :: "'p"
    and measured regulates departs :: "'p \<Rightarrow> bool"
  assumes "measured lower \<and> \<not> regulates lower"
    "departs lower"
  shows "(measured lower \<and> departs lower) \<and> \<not> (\<forall> p. departs p \<longrightarrow> regulates p)"
  using assms by blast

lemma the_claim_that_a_delight_before_consent_is_venial_would_bound_the_deliberate_consents_gravity_only_if_consent_could_add_no_perfection_to_the_act:
  fixes movement assent :: "'a"
    and mortal :: "'a \<Rightarrow> bool"
  assumes "\<not> mortal movement"
    "mortal assent \<longrightarrow> mortal movement"
  shows "\<not> mortal assent"
  using assms by blast

lemma deliberation_can_remove_the_incompleteness_that_made_a_gravely_disordered_movement_merely_venial_before_assent:
  fixes first consent :: "'a"
    and objectOf :: "'a \<Rightarrow> 'g"
    and permittedToMature mortal :: "'a \<Rightarrow> bool"
  assumes "objectOf first = objectOf consent"
    "\<not> mortal first"
    "permittedToMature consent"
    "\<forall> a. permittedToMature a \<longrightarrow> mortal a"
  shows "(objectOf first = objectOf consent \<and> mortal consent) \<and> \<not> (\<forall> x y. objectOf x = objectOf y \<longrightarrow> mortal y \<longrightarrow> mortal x)"
  using assms by blast

lemma pleasure_in_reflecting_can_take_its_moral_character_from_the_reflection_and_can_remain_innocent_where_the_deed_considered_would_be_wrong:
  fixes study wrongDeed :: "'a"
    and reflection permissible mortal :: "'a \<Rightarrow> bool"
  assumes "reflection study \<and> permissible study"
    "\<forall> a. permissible a \<longrightarrow> \<not> mortal a"
    "mortal wrongDeed"
  shows "(reflection study \<and> \<not> mortal study) \<and> study \<noteq> wrongDeed"
  using assms by metis

lemma the_argument_about_the_goodness_of_a_thought_reaches_the_pleasure_whose_object_is_thinking_rather_than_every_pleasure_occasioned_by_a_thought:
  fixes reflectionApproval deedApproval :: "'a"
    and thinking deed :: "'o"
    and objectOf :: "'a \<Rightarrow> 'o"
    and occursWhileThinking :: "'a \<Rightarrow> bool"
  assumes "occursWhileThinking reflectionApproval \<and> occursWhileThinking deedApproval"
    "objectOf reflectionApproval = thinking \<and> objectOf deedApproval = deed"
    "thinking \<noteq> deed"
  shows "(objectOf reflectionApproval \<noteq> objectOf deedApproval) \<and> \<not> (\<forall> a. occursWhileThinking a \<longrightarrow> objectOf a = thinking)"
  using assms by metis

lemma bodily_pleasure_shared_by_a_marital_and_an_adulterous_act_is_insufficient_by_itself_to_specify_the_wrong:
  fixes marriage adultery :: "'a"
    and pleasurable disordered :: "'a \<Rightarrow> bool"
  assumes "pleasurable marriage \<and> pleasurable adultery"
    "\<not> disordered marriage \<and> disordered adultery"
  shows "(pleasurable marriage \<and> pleasurable adultery) \<and> \<not> (\<forall> a. pleasurable a \<longrightarrow> disordered a)"
  using assms by blast

lemma declining_to_execute_a_deed_because_it_is_forbidden_does_not_erase_the_agents_present_approval_of_the_deed_as_imagined:
  fixes assent :: "'a"
    and approvesWrong plans disordered :: "'a \<Rightarrow> bool"
  assumes "approvesWrong assent"
    "\<not> plans assent"
    "\<forall> a. approvesWrong a \<longrightarrow> disordered a"
  shows "(disordered assent \<and> \<not> plans assent) \<and> \<not> (\<forall> a. disordered a \<longrightarrow> plans a)"
  using assms by blast

lemma an_a_fortiori_comparison_from_a_more_serious_external_wrong_presupposes_that_the_same_kind_of_pleasure_is_compared_in_both_cases:
  fixes thoughtsOfLesser thoughtsOfGreater :: "'a"
    and mortalAssent :: "'a \<Rightarrow> bool"
  assumes "\<not> mortalAssent thoughtsOfGreater"
    "mortalAssent thoughtsOfLesser \<longrightarrow> mortalAssent thoughtsOfGreater"
  shows "\<not> mortalAssent thoughtsOfLesser"
  using assms by blast

lemma approval_of_an_unjust_losing_of_life_and_approval_of_reflecting_about_it_can_differ_while_the_deed_considered_is_the_same:
  fixes inquiry approval :: "'a"
    and topic :: "'a \<Rightarrow> 'o"
    and endorsesDeed mortal :: "'a \<Rightarrow> bool"
  assumes "topic inquiry = topic approval"
    "\<not> mortal inquiry \<and> endorsesDeed approval"
    "\<forall> a. endorsesDeed a \<longrightarrow> mortal a"
  shows "(topic inquiry = topic approval \<and> mortal approval) \<and> \<not> (\<forall> x y. topic x = topic y \<longrightarrow> mortal y \<longrightarrow> mortal x)"
  using assms by blast

lemma daily_use_of_the_lords_prayer_for_venial_faults_does_not_identify_every_fault_for_which_the_prayer_is_prescribed_as_venial:
  fixes assent :: "'a"
    and pray venial :: "'a \<Rightarrow> bool"
  assumes "pray assent"
    "\<forall> a. pray a \<longrightarrow> venial a"
  shows "venial assent"
  using assms by blast

lemma the_same_petition_for_forgiveness_can_be_said_for_venial_and_for_mortal_fault:
  fixes daily grave :: "'a"
    and pray venial mortal :: "'a \<Rightarrow> bool"
  assumes "pray daily \<and> pray grave"
    "venial daily \<and> mortal grave"
    "\<forall> a. mortal a \<longrightarrow> \<not> venial a"
  shows "(pray daily \<and> pray grave) \<and> \<not> (\<forall> a. pray a \<longrightarrow> venial a)"
  using assms by blast

lemma augustines_condition_unless_forgiven_and_the_distinction_of_assent_from_execution_support_the_possibility_of_grave_interior_consent:
  fixes indulgence :: "'a"
    and willsSavor plans liableWithoutRemission grave :: "'a \<Rightarrow> bool"
  assumes "willsSavor indulgence"
    "\<not> plans indulgence"
    "\<forall> a. willsSavor a \<longrightarrow> liableWithoutRemission a"
    "\<forall> a. liableWithoutRemission a \<longrightarrow> grave a"
  shows "(grave indulgence \<and> \<not> plans indulgence) \<and> \<not> (\<forall> a. grave a \<longrightarrow> plans a)"
proof -
  have rule: "\<forall>a. willsSavor a \<longrightarrow> grave a" using assms(3,4) by blast
  note r = prolonged_delight_can_be_grave_without_a_plan_for_external_execution[where indulgence=indulgence and lingers=willsSavor and plan=plans and grave=grave, OF assms(1,2) rule]
  from r assms(2) show ?thesis by blast
qed

lemma the_teacher_can_approve_understanding_a_wrong_deed_while_another_agent_approves_the_wrong_deed_itself_under_the_same_topic:
  fixes teacher indulging :: "'a"
    and topic :: "'a \<Rightarrow> 'o"
    and usefulReflection consentsToDeed conforms mortal :: "'a \<Rightarrow> bool"
  assumes "topic teacher = topic indulging"
    "usefulReflection teacher"
    "\<forall> a. usefulReflection a \<longrightarrow> \<not> mortal a"
    "consentsToDeed indulging"
    "\<forall> a. consentsToDeed a \<longrightarrow> conforms a"
    "\<forall> a. conforms a \<longrightarrow> mortal a"
  shows "(\<not> mortal teacher \<and> mortal indulging) \<and> \<not> (\<forall> x y. topic x = topic y \<longrightarrow> mortal y \<longrightarrow> mortal x)"
proof -
  note m = consent_to_delight_can_conform_the_will_to_its_object[where consentsToDelightInGraveAct=consentsToDeed and conformsToGraveObject=conforms and mortal=mortal and a=indulging, OF assms(4-6)]
  from m assms(1-3) show ?thesis by blast
qed

end
