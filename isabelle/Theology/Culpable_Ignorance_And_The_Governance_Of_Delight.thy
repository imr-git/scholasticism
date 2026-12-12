theory Culpable_Ignorance_And_The_Governance_Of_Delight
  imports Lombard_Consent_And_Free_Judgment_Arguments Sensory_Movements_Deliberation_And_The_Last_End
begin

lemma excusing_some_ignorance_would_exclude_fault_from_reason_only_if_every_rational_defect_were_equally_excusing:
  fixes caseOfError :: "'a"
    and defect excuses culpable :: "'a \<Rightarrow> bool"
  assumes "defect caseOfError"
    "\<forall> a. defect a \<longrightarrow> excuses a"
    "\<forall> a. excuses a \<longrightarrow> \<not> culpable a"
  shows "\<not> culpable caseOfError"
  using assms by blast

lemma ignorance_of_something_beyond_ones_capacity_and_neglect_of_an_accessible_duty_of_knowledge_need_different_assessments:
  fixes inaccessible neglected :: "'a"
    and misses canKnow oughtKnow imputable :: "'a \<Rightarrow> bool"
  assumes "misses inaccessible \<and> \<not> canKnow inaccessible"
    "\<forall> a. imputable a \<longrightarrow> canKnow a"
    "misses neglected \<and> canKnow neglected \<and> oughtKnow neglected"
    "\<forall> a. misses a \<longrightarrow> canKnow a \<longrightarrow> oughtKnow a \<longrightarrow> imputable a"
  shows "(\<not> imputable inaccessible \<and> imputable neglected) \<and> \<not> (\<forall> a. misses a \<longrightarrow> \<not> imputable a)"
  using assms by blast

lemma reason_would_be_excluded_if_the_first_subject_were_prior_to_every_other_subject_in_the_very_order_in_which_reason_precedes_will:
  fixes reason will :: "'p"
    and before :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and eligible :: "'p \<Rightarrow> bool"
  assumes "before reason will"
    "\<forall> p. eligible p \<longrightarrow> before will p"
    "\<forall> x y. before x y \<longrightarrow> \<not> before y x"
  shows "\<not> eligible reason"
  using assms by blast

lemma reason_can_direct_the_object_of_willing_and_will_can_move_the_exercise_of_reason_in_distinct_respects:
  fixes reason will :: "'p"
    and object exercise :: "'r"
    and moves :: "'p \<Rightarrow> 'p \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "moves reason will object"
    "moves will reason exercise"
    "object \<noteq> exercise"
  shows "(moves reason will object \<and> moves will reason exercise) \<and> \<not> (\<forall> r s. moves reason will r \<longrightarrow> moves will reason s \<longrightarrow> r = s)"
  using assms by blast

lemma the_objection_about_natural_differences_in_intelligence_excludes_blame_for_a_defect_that_is_in_fact_beyond_control:
  fixes naturalDefect :: "'a"
    and underControl personallyCulpable :: "'a \<Rightarrow> bool"
  assumes "\<not> underControl naturalDefect"
    "\<forall> a. personallyCulpable a \<longrightarrow> underControl a"
  shows "\<not> personallyCulpable naturalDefect"
  using assms by blast

lemma two_offices_in_which_fault_can_be_found_can_belong_to_one_rational_mind:
  fixes higher lower :: "'p"
    and bearer :: "'p \<Rightarrow> 'm"
    and attendsEternal admitsFault :: "'p \<Rightarrow> bool"
  assumes "bearer higher = bearer lower"
    "attendsEternal higher"
    "\<not> attendsEternal lower"
    "admitsFault higher \<and> admitsFault lower"
  shows "(higher \<noteq> lower \<and> bearer higher = bearer lower) \<and> admitsFault higher \<and> admitsFault lower"
proof -
  note r = distinct_offices_of_one_reason_do_not_require_two_rational_souls[where higher=higher and lower=lower and bearer=bearer and attendsEternal=attendsEternal, OF assms(1-3)]
  from r assms(4) show ?thesis by (rule conjI)
qed

lemma neglecting_accessible_truth_and_failing_after_deliberation_to_direct_an_appetite_are_two_possible_rational_faults:
  fixes ignorance permission :: "'a"
    and misses canKnow oughtKnow negligent judged allows misdirects :: "'a \<Rightarrow> bool"
  assumes "misses ignorance \<and> canKnow ignorance \<and> oughtKnow ignorance"
    "\<forall> a. misses a \<longrightarrow> canKnow a \<longrightarrow> oughtKnow a \<longrightarrow> negligent a"
    "judged permission \<and> allows permission"
    "\<forall> a. judged a \<longrightarrow> allows a \<longrightarrow> misdirects a"
  shows "negligent ignorance \<and> misdirects permission"
proof -
  have e: "misses ignorance" and a: "canKnow ignorance" and d: "oughtKnow ignorance" using assms(1) by blast+
  note r = culpable_error_requires_the_possibility_and_duty_of_knowing[where fails=misses and knowsPossible=canKnow and dutyToKnow=oughtKnow and negligent=negligent and caseAtHand=ignorance, OF e a d assms(2)]
  from r assms(3,4) show ?thesis by blast
qed

lemma distinguishing_the_appetitive_and_apprehensive_faculties_does_not_settle_whether_delight_can_also_involve_fault_of_direction:
  fixes delight :: "'a"
    and appetite reason :: "'p"
    and proximate :: "'a \<Rightarrow> 'p"
    and faultIn :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "proximate delight = appetite"
    "reason \<noteq> appetite"
    "\<forall> a p. faultIn a p \<longrightarrow> p = proximate a"
  shows "\<not> faultIn delight reason"
  using assms by metis

lemma one_delight_can_have_appetite_as_its_proximate_source_and_reason_as_its_first_moving_principle:
  fixes delight :: "'a"
    and appetite reason :: "'p"
    and proximate firstMover :: "'a \<Rightarrow> 'p"
  assumes "proximate delight = appetite"
    "firstMover delight = reason"
    "appetite \<noteq> reason"
  shows "(proximate delight = appetite \<and> firstMover delight = reason) \<and> proximate delight \<noteq> firstMover delight"
  using assms by metis

lemma an_argument_from_a_sensory_object_excludes_rational_responsibility_only_if_responsibility_is_confined_to_the_immediate_object_of_the_facultys_own_act:
  fixes pleasure :: "'o"
    and sensible properCognitive rationalResponsibility :: "'o \<Rightarrow> bool"
  assumes "sensible pleasure \<and> \<not> properCognitive pleasure"
    "\<forall> x. rationalResponsibility x \<longrightarrow> properCognitive x"
  shows "\<not> rationalResponsibility pleasure"
  using assms by blast

lemma reasons_directive_office_can_extend_to_a_sensory_pleasure_that_is_not_the_proper_object_of_its_act_of_knowing:
  fixes object :: "'o"
    and sensible governable properCognitive underDirection :: "'o \<Rightarrow> bool"
  assumes "sensible object \<and> governable object \<and> \<not> properCognitive object"
    "\<forall> x. governable x \<longrightarrow> underDirection x"
  shows "(sensible object \<and> underDirection object) \<and> \<not> (\<forall> x. underDirection x \<longrightarrow> properCognitive x)"
  using assms by blast

lemma a_difference_in_duration_cannot_assign_a_delight_to_a_new_power_if_duration_is_the_only_difference_between_the_cases:
  fixes long short :: "'a"
    and duration :: "'a \<Rightarrow> nat"
    and faculty :: "'a \<Rightarrow> 'p"
  assumes "duration short < duration long"
    "faculty short = faculty long"
  shows "\<not> (\<forall> x y. faculty x = faculty y \<longrightarrow> duration x = duration y)"
  using assms by (metis less_irrefl)

lemma equal_clock_time_can_accompany_deliberate_indulgence_in_one_case_and_prompt_rejection_in_another:
  fixes indulged rejected :: "'a"
    and duration :: "'a \<Rightarrow> nat"
    and willinglyRetains morose :: "'a \<Rightarrow> bool"
  assumes "duration indulged = duration rejected"
    "willinglyRetains indulged \<and> \<not> willinglyRetains rejected"
    "\<forall> a. morose a \<longleftrightarrow> willinglyRetains a"
  shows "(morose indulged \<and> \<not> morose rejected) \<and> \<not> (\<forall> x y. duration x = duration y \<longrightarrow> morose x \<longrightarrow> morose y)"
  using assms by blast

lemma the_woman_eating_alone_figures_consent_to_the_delight_of_thought_without_a_decision_to_execute_the_action:
  fixes episode :: "'a"
    and lowerAssent enjoysThought commandsDeed :: "'a \<Rightarrow> bool"
  assumes "lowerAssent episode \<and> enjoysThought episode"
    "\<not> commandsDeed episode"
  shows "(lowerAssent episode \<and> \<not> commandsDeed episode) \<and> \<not> (\<forall> a. lowerAssent a \<longrightarrow> commandsDeed a)"
  using assms by blast

lemma the_deliberate_permission_of_a_recognized_disordered_movement_can_be_a_fault_of_reason_without_a_positive_command_to_provoke_it:
  fixes movement :: "'a"
    and judged canRestrain permits directsBadly commands :: "'a \<Rightarrow> bool"
  assumes "judged movement"
    "canRestrain movement"
    "permits movement"
    "\<forall> a. judged a \<longrightarrow> canRestrain a \<longrightarrow> permits a \<longrightarrow> directsBadly a"
    "\<not> commands movement"
  shows "(directsBadly movement \<and> \<not> commands movement) \<and> \<not> (\<forall> a. directsBadly a \<longrightarrow> commands a)"
proof -
  note r = deliberately_allowing_disorder_implicates_reason[where judgedDisordered=judged and canRestrain=canRestrain and permits=permits and failureOfDirection=directsBadly and movement=movement, OF assms(1-4)]
  from r assms(5) show ?thesis by blast
qed

end
