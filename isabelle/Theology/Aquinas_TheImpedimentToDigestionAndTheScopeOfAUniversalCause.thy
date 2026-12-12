theory Aquinas_TheImpedimentToDigestionAndTheScopeOfAUniversalCause
  imports Aquinas_ThePhysicianTheTeacherAndTheReachOfAPlan
begin

lemma ordering_by_the_good_would_exclude_all_evil_only_if_the_whole_order_preserved_every_good_due_to_each_particular:
  fixes patient :: "'subject"
    and health :: "'feature"
    and ordered :: "'subject \<Rightarrow> bool"
    and due has :: "'subject \<Rightarrow> 'feature \<Rightarrow> bool"
  assumes "ordered patient"
    "due patient health \<and> \<not> has patient health"
  shows "\<not> (\<forall> x f. ordered x \<longrightarrow> due x f \<longrightarrow> has x f) \<and> (\<exists> x f. ordered x \<and> due x f \<and> \<not> has x f)"
  using assms by blast

lemma a_single_unqualified_sense_of_chance_would_make_a_chance_event_a_counterexample_to_universal_preordination:
  fixes occurrence :: "'event"
    and chance planned :: "'event \<Rightarrow> bool"
  assumes "chance occurrence"
    "\<forall> e. planned e \<longrightarrow> \<not> chance e"
  shows "\<not> (\<forall> e. planned e) \<and> \<not> planned occurrence"
  using chance_would_be_excluded_if_an_event_provided_for_in_any_respect_could_not_be_accidental_in_any_respect[where meeting=occurrence and fortuitous=chance and provided=planned, OF assms] assms by blast

lemma invariance_of_the_assignment_of_modes_does_not_force_the_necessary_mode_on_a_second_effect_assigned_a_different_mode:
  fixes first second :: "'event"
    and assigned actual :: "'event \<Rightarrow> 'mode"
  assumes "\<forall> e. actual e = assigned e"
    "assigned first \<noteq> assigned second"
  shows "actual first \<noteq> actual second \<and> \<not> (\<forall> e. actual e = actual first)"
  using stability_of_the_correspondence_between_planned_and_actual_modes_is_compatible_with_two_different_actual_modes[where one=first and other=second and assigned=assigned and actual=actual, OF assms] .

lemma mordecais_petition_can_affirm_human_attempts_at_destruction_while_denying_that_any_adversary_can_prevent_the_intended_rescue:
  fixes enemy :: "'agent"
    and threatens canPrevent :: "'agent \<Rightarrow> bool"
    and rescueIntended :: "bool"
  assumes "threatens enemy"
    "rescueIntended"
    "\<forall> a. rescueIntended \<longrightarrow> \<not> canPrevent a"
  shows "(threatens enemy \<and> \<not> canPrevent enemy) \<and> \<not> (\<exists> a. canPrevent a)"
  using assms by blast

lemma coarse_food_can_explain_an_indigestion_outside_the_nutritive_power_while_its_own_causal_order_falls_within_the_universal_order:
  fixes indigestion :: "'event"
    and nutrition coarseFood :: "'cause"
    and inCause :: "'event \<Rightarrow> 'cause \<Rightarrow> bool"
    and universal :: "'event \<Rightarrow> bool"
  assumes "\<not> inCause indigestion nutrition"
    "inCause indigestion coarseFood"
    "\<forall> e c. inCause e c \<longrightarrow> universal e"
  shows "(\<not> inCause indigestion nutrition \<and> universal indigestion) \<and> nutrition \<noteq> coarseFood"
  using an_event_outside_one_particular_order_can_remain_in_universal_order[where event=indigestion and particularOrder=nutrition and other=coarseFood and within=inCause and universal=universal, OF assms] assms(1,2) by metis

lemma universal_reduction_of_impeding_causes_closes_the_case_even_when_the_normal_particular_cause_fails:
  fixes regular universal :: "'event \<Rightarrow> bool"
    and responsible :: "'cause \<Rightarrow> 'event \<Rightarrow> bool"
    and subordinate :: "'cause \<Rightarrow> bool"
  assumes "\<forall> e. regular e \<longrightarrow> universal e"
    "\<forall> e. \<not> regular e \<longrightarrow> (\<exists> c. responsible c e)"
    "\<forall> c. subordinate c"
    "\<forall> c e. subordinate c \<longrightarrow> responsible c e \<longrightarrow> universal e"
  shows "\<forall> e. universal e"
  using assms by blast

lemma the_good_subject_required_by_the_particular_privation_keeps_an_existing_evil_within_the_order_of_being:
  fixes patient :: "'thing"
    and quality :: "'feature"
    and evilIn capacity :: "'thing \<Rightarrow> 'feature \<Rightarrow> bool"
    and good ordered :: "'thing \<Rightarrow> bool"
  assumes "evilIn patient quality"
    "\<forall> x f. evilIn x f \<longrightarrow> capacity x f"
    "\<forall> x f. capacity x f \<longrightarrow> good x"
    "\<forall> x. good x \<longrightarrow> ordered x"
  shows "(evilIn patient quality \<and> good patient \<and> ordered patient) \<and> \<not> (\<forall> x f. evilIn x f \<longrightarrow> \<not> ordered x)"
  using the_subject_of_a_privation_is_good_in_a_respect[where evilIn=evilIn and dueCapacity=capacity and goodSubject=good, OF assms(2,3)] assms by blast

lemma a_chance_event_for_the_particular_agent_can_still_belong_to_the_providence_under_which_augustine_denies_absolute_chance:
  fixes meeting :: "'event"
    and withinLocal provided absoluteChance :: "'event \<Rightarrow> bool"
  assumes "\<not> withinLocal meeting"
    "\<forall> e. provided e"
    "\<forall> e. absoluteChance e \<longrightarrow> \<not> provided e"
  shows "(\<not> withinLocal meeting \<and> provided meeting \<and> \<not> absoluteChance meeting) \<and> \<not> (\<forall> e. \<not> withinLocal e \<longrightarrow> absoluteChance e)"
  using assms by blast

lemma a_contingent_proximate_failure_can_itself_be_provided_for_without_making_its_outcome_necessary:
  fixes failure :: "'event"
    and provided occurs contingent necessary :: "'event \<Rightarrow> bool"
  assumes "provided failure"
    "\<forall> e. provided e \<longrightarrow> occurs e \<and> contingent e"
    "\<forall> e. contingent e \<longrightarrow> \<not> necessary e"
  shows "(occurs failure \<and> contingent failure) \<and> \<not> (\<forall> e. provided e \<longrightarrow> necessary e)"
  using an_infallibly_realized_order_can_include_an_event_willed_to_happen_contingently[where event=failure and providedContingently=provided and occurs=occurs and contingent=contingent and necessary=necessary, OF assms] assms by blast

end
