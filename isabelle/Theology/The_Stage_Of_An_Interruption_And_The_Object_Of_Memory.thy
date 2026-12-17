theory The_Stage_Of_An_Interruption_And_The_Object_Of_Memory
  imports The_Portions_Of_The_Sign_And_The_Assembly_Represented
begin

lemma the_ordinary_obligation_of_the_celebrant_to_receive_can_become_physically_impossible_for_that_same_person:
  fixes priest :: "'p"
    and consecrates offers calledToParticipate mustReceive canFinish :: "'p \<Rightarrow> bool"
  assumes "consecrates priest"
    "\<forall> p. consecrates p \<longrightarrow> offers p"
    "\<forall> p. offers p \<longrightarrow> calledToParticipate p"
    "\<forall> p. calledToParticipate p \<longrightarrow> mustReceive p"
    "\<not> canFinish priest"
  shows "(mustReceive priest \<and> \<not> canFinish priest) \<and> \<not> (\<forall> p. mustReceive p \<longrightarrow> canFinish p)"
proof -
  have h: "mustReceive priest" by (rule the_celebrant_is_to_participate_in_the_offering_he_makes[where celebrant=priest and consecrates=consecrates and offers=offers and calledToParticipate=calledToParticipate and mustReceive=mustReceive, OF assms(1-4)])
  from h assms(5) show ?thesis by blast
qed

lemma a_genuine_interruption_after_consecration_has_begun_can_call_for_completion_by_another_priest_without_licensing_voluntary_abandonment:
  fixes interrupted voluntary :: "'c"
    and begun genuine substituteMayFinish abandonFreely :: "'c \<Rightarrow> bool"
  assumes "begun interrupted"
    "genuine interrupted"
    "\<forall> c. begun c \<longrightarrow> genuine c \<longrightarrow> substituteMayFinish c"
    "\<not> genuine voluntary"
    "\<forall> c. abandonFreely c \<longrightarrow> genuine c"
  shows "substituteMayFinish interrupted \<and> \<not> abandonFreely voluntary"
  using assms by blast

lemma if_each_of_two_exhaustive_responses_to_a_newly_remembered_obstacle_were_sinful_the_priest_would_face_a_real_dilemma:
  fixes act :: "'a"
    and receives sinful :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. receives a \<longrightarrow> sinful a"
    "\<forall> a. \<not> receives a \<longrightarrow> sinful a"
  shows "sinful act"
  using assms by blast

lemma a_remembered_obstacle_can_have_different_consequences_before_and_after_the_point_at_which_completion_of_the_rite_is_due:
  fixes before after :: "'c"
    and initiated remembers noScandal completionDue saferToStop :: "'c \<Rightarrow> bool"
  assumes "\<not> initiated before \<and> initiated after"
    "remembers before \<and> remembers after"
    "noScandal before"
    "\<forall> c. \<not> initiated c \<longrightarrow> remembers c \<longrightarrow> noScandal c \<longrightarrow> saferToStop c"
    "\<forall> c. initiated c \<longrightarrow> remembers c \<longrightarrow> completionDue c"
  shows "(saferToStop before \<and> completionDue after) \<and> before \<noteq> after"
  using assms by metis

lemma an_ordinary_requirement_read_without_a_safety_exception_would_place_receipt_of_an_unsafe_gift_under_conflicting_obligations:
  fixes danger :: "'c"
    and hazardous mustReceive forbiddenToReceive :: "'c \<Rightarrow> bool"
  assumes "hazardous danger"
    "\<forall> c. hazardous c \<longrightarrow> forbiddenToReceive c"
    "mustReceive danger"
  shows "mustReceive danger \<and> forbiddenToReceive danger"
  using assms by blast

lemma the_norm_of_completion_does_not_require_a_person_to_receive_or_to_pass_to_another_a_gift_known_to_be_dangerous:
  fixes danger :: "'c"
    and hazardous mayReceive mayGive completionPossible :: "'c \<Rightarrow> bool"
  assumes "hazardous danger"
    "\<forall> c. hazardous c \<longrightarrow> \<not> mayReceive c \<and> \<not> mayGive c"
    "completionPossible danger"
  shows "(\<not> mayReceive danger \<and> \<not> mayGive danger) \<and> \<not> (\<forall> c. completionPossible c \<longrightarrow> mayReceive c)"
  using assms by blast

lemma treating_every_omission_in_the_chalice_as_a_missing_constitutive_element_would_make_every_such_omission_a_defect_in_the_whole_offering:
  fixes caseOfOmission :: "'c"
    and waterMissing wineMissing completeChalice entireOffering :: "'c \<Rightarrow> bool"
  assumes "waterMissing caseOfOmission \<or> wineMissing caseOfOmission"
    "\<forall> c. waterMissing c \<or> wineMissing c \<longrightarrow> \<not> completeChalice c"
    "\<forall> c. entireOffering c \<longrightarrow> completeChalice c"
  shows "\<not> entireOffering caseOfOmission"
  using assms by blast

lemma neglecting_the_required_water_and_lacking_the_wine_needed_as_matter_have_different_consequences_for_validity:
  fixes noWater noWine :: "'c"
    and valid mixed required wine :: "'c \<Rightarrow> bool"
  assumes "valid noWater"
    "\<not> mixed noWater"
    "required noWater"
    "\<not> wine noWine"
    "\<forall> c. valid c \<longrightarrow> wine c"
  shows "(required noWater \<and> \<not> (\<forall> c. valid c \<longrightarrow> mixed c)) \<and> \<not> valid noWine"
proof -
  have h: "required noWater \<and> \<not> (\<forall>c. valid c \<longrightarrow> mixed c)" by (rule an_obligatory_mixture_can_be_omitted_in_a_valid_case_although_it_remains_obligatory[where omission=noWater and valid=valid and mixed=mixed and required=required, OF assms(1-3)])
  from h assms(4,5) show ?thesis by blast
qed

lemma a_failure_to_recall_saying_the_words_leaves_two_possible_histories_if_recall_is_not_assumed_to_track_every_utterance:
  fixes spoken omitted :: "'h"
    and remembers said :: "'h \<Rightarrow> bool"
  assumes "\<not> remembers spoken \<and> \<not> remembers omitted"
    "said spoken \<and> \<not> said omitted"
  shows "\<not> (\<forall> h. \<not> remembers h \<longrightarrow> \<not> said h) \<and> \<not> (\<forall> h. \<not> remembers h \<longrightarrow> said h)"
  using assms by blast

lemma attention_to_what_one_is_saying_does_not_entail_a_later_memory_of_having_said_it:
  fixes act :: "'e"
    and attendedContent said markedAsPast remembersSaying :: "'e \<Rightarrow> bool"
  assumes "attendedContent act"
    "said act"
    "\<not> markedAsPast act"
    "\<forall> e. remembersSaying e \<longrightarrow> markedAsPast e"
  shows "(attendedContent act \<and> said act \<and> \<not> remembersSaying act) \<and> \<not> (\<forall> e. \<not> remembersSaying e \<longrightarrow> \<not> said e)"
  using assms by blast

lemma an_accident_that_prevents_the_threefold_fraction_from_being_executed_as_prescribed_would_require_repetition_if_each_ceremonial_detail_were_essential:
  fixes accident :: "'c"
    and followsFraction complete :: "'c \<Rightarrow> bool"
  assumes "\<not> followsFraction accident"
    "\<forall> c. complete c \<longrightarrow> followsFraction c"
  shows "\<not> complete accident"
  using assms by blast

lemma a_failure_in_figuring_the_state_of_the_mystical_body_need_not_defeat_the_completed_sacrifice:
  fixes accident :: "'c"
    and completedEssential fullFigure repeatNecessary :: "'c \<Rightarrow> bool"
  assumes "completedEssential accident"
    "\<not> fullFigure accident"
    "\<forall> c. repeatNecessary c \<longrightarrow> \<not> completedEssential c"
  shows "(\<not> fullFigure accident \<and> \<not> repeatNecessary accident) \<and> \<not> (\<forall> c. \<not> fullFigure c \<longrightarrow> repeatNecessary c)"
  using assms by blast

lemma an_irreversible_loss_would_preclude_any_fitting_response_only_if_the_only_response_were_full_restitution_of_the_original_state:
  fixes loss :: "'c"
    and restores fittingResponse :: "'c \<Rightarrow> bool"
  assumes "\<not> restores loss"
    "\<forall> c. fittingResponse c \<longrightarrow> restores c"
  shows "\<not> fittingResponse loss"
  using assms by blast

lemma the_same_external_mishap_can_receive_different_penitential_assessments_when_its_cause_differs:
  fixes excess illness :: "'c"
    and outcome penance :: "'c \<Rightarrow> nat"
  assumes "outcome excess = outcome illness"
    "penance excess = 40"
    "penance illness = 7"
  shows "(penance excess \<noteq> penance illness) \<and> \<not> (\<forall> a b. outcome a = outcome b \<longrightarrow> penance a = penance b)"
proof -
  have d: "penance excess \<noteq> penance illness" using assms(2,3) by simp
  from d assms(1) show ?thesis by blast
qed

lemma the_premise_that_the_church_does_not_command_the_impossible_excludes_a_duty_to_accomplish_a_physically_impossible_action:
  fixes originalAction :: "'a"
    and required possible :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. required a \<longrightarrow> possible a"
    "\<not> possible originalAction"
  shows "\<not> required originalAction"
  using assms by blast

lemma the_opportunity_for_prevention_precedes_a_defect_while_repair_or_penitence_addresses_an_event_already_past:
  fixes warning defect response :: "nat"
    and repairPossible negligent :: "bool"
    and fittingPenance :: "bool"
  assumes "warning < defect"
    "defect < response"
    "\<not> repairPossible"
    "negligent"
    "negligent \<longrightarrow> \<not> repairPossible \<longrightarrow> fittingPenance"
  shows "(warning < response \<and> warning \<noteq> response) \<and> fittingPenance"
proof -
  have h: "warning < response \<and> warning \<noteq> response" by (rule prevention_and_correction_address_different_times_relative_to_a_defect[where warning=warning and defect=defect and remedy=response, OF assms(1,2)])
  from h assms(3-5) show ?thesis by blast
qed

end
