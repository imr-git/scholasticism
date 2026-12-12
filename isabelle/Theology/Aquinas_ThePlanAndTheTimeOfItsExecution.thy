theory Aquinas_ThePlanAndTheTimeOfItsExecution
  imports Aquinas_TheEndBeyondNaturalCapacity
begin

lemma if_every_action_transferred_a_change_the_plan_itself_would_posit_a_reception:
  fixes plan :: "'kind"
    and person :: "'person"
    and action :: "'kind \<Rightarrow> bool"
    and reception :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and alters :: "'person \<Rightarrow> bool"
  assumes "action plan"
    "\<forall> e. action e \<longrightarrow> reception e person"
    "\<forall> e x. reception e x \<longrightarrow> alters x"
  shows "reception plan person \<and> alters person"
  using assms by auto

lemma the_objection_derives_a_present_subject_by_treating_both_instances_of_destination_as_actual_sending:
  fixes recipient :: "'kind"
    and predestined intended sent existsNow :: "'kind \<Rightarrow> bool"
  assumes "predestined recipient"
    "\<forall> x. predestined x \<longrightarrow> intended x"
    "\<forall> x. intended x \<longrightarrow> sent x"
    "\<forall> x. sent x \<longrightarrow> existsNow x"
  shows "sent recipient \<and> existsNow recipient"
  using assms by auto

lemma predication_of_sonship_before_and_after_the_assumption_excludes_begun_sonship_despite_temporal_humanity:
  fixes before now :: "'kind"
    and son human :: "'kind \<Rightarrow> bool"
    and appointed begins :: "bool"
  assumes "\<forall> t. son t"
    "begins \<longrightarrow> (\<exists> t. \<not> son t)"
    "human now"
    "appointed"
    "\<not> human before"
  shows "(son before \<and> \<not> human before) \<and> (son now \<and> human now) \<and> (appointed \<and> \<not> begins)"
  using predestination_of_a_temporal_human_state_does_not_make_the_eternal_sonship_begin[where now=now and son=son and human=human and appointed=appointed and begins=begins, OF assms(1-4)] assms(1,5) by blast

lemma preparation_entails_a_new_disposition_in_the_recipient_if_every_preparation_is_receptive:
  fixes benefit :: "'kind"
    and person :: "'person"
    and prepared receptive :: "'kind \<Rightarrow> bool"
    and disposes :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "prepared benefit"
    "\<forall> g. prepared g \<longrightarrow> receptive g"
    "\<forall> g. receptive g \<longrightarrow> disposes g person"
  shows "disposes benefit person"
  using assms by auto

lemma putting_temporal_grace_inside_the_essence_of_a_decree_would_exclude_its_location_in_an_eternal_agent:
  fixes grace decree :: "'kind"
    and temporal eternal inGod :: "'kind \<Rightarrow> bool"
    and component :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "temporal grace"
    "component grace decree"
    "\<forall> x y. temporal x \<longrightarrow> component x y \<longrightarrow> temporal y"
    "\<forall> x. temporal x \<longrightarrow> \<not> eternal x"
    "\<forall> x. inGod x \<longrightarrow> eternal x"
  shows "temporal decree \<and> \<not> inGod decree"
  using assms by auto

lemma the_foreknowledge_of_prepared_gifts_has_its_subject_in_the_knower_while_its_scope_is_narrower_than_foreknowledge:
  fixes fault :: "'kind"
    and knower :: "'person"
    and future foreknown prepared good :: "'kind \<Rightarrow> bool"
    and located :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "future fault"
    "\<not> good fault"
    "\<forall> x. future x \<longrightarrow> foreknown x"
    "\<forall> x. prepared x \<longrightarrow> good x"
    "\<forall> x. prepared x \<longrightarrow> foreknown x"
    "\<forall> x. foreknown x \<longrightarrow> located x knower"
  shows "(\<forall> x. prepared x \<longrightarrow> located x knower) \<and> \<not> (\<forall> x. foreknown x \<longrightarrow> prepared x)"
  using foreknowledge_has_a_wider_range_than_the_preparation_of_grace[where fault=fault and future=future and foreknown=foreknown and prepared=prepared and good=good, OF assms(1-5)] assms(6) by blast

lemma a_plan_in_the_divine_intellect_can_be_executed_in_the_recipient_by_calling_and_glorifying:
  fixes god recipient :: "'person"
    and planFor :: "'person \<Rightarrow> 'kind"
    and belongs :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and predestined called justified glorified :: "'person \<Rightarrow> bool"
  assumes "predestined recipient"
    "\<forall> x. predestined x \<longrightarrow> belongs (planFor x) god"
    "\<forall> x. predestined x \<longrightarrow> called x"
    "\<forall> x. called x \<longrightarrow> justified x"
    "\<forall> x. justified x \<longrightarrow> glorified x"
  shows "belongs (planFor recipient) god \<and> called recipient \<and> justified recipient \<and> glorified recipient"
  proof -
  have effect: "\<forall> x. called x \<longrightarrow> predestined x \<longrightarrow> glorified x" using assms(4,5) by blast
  have h: "belongs (planFor recipient) god \<and> called recipient \<and> glorified recipient" using the_plan_and_its_execution_in_the_recipient[where god=god and goalFor=planFor and belongsTo=belongs and predestined=predestined and called=called and glorified=glorified, OF assms(2,3) effect] assms(1) by blast
  show ?thesis using h assms(4) by blast
qed

lemma an_immanent_plan_and_a_transitive_execution_falsify_a_uniform_rule_of_passive_change:
  fixes plan execution :: "'kind"
    and act immanent transitive changesPatient :: "'kind \<Rightarrow> bool"
  assumes "act plan \<and> immanent plan"
    "transitive execution"
    "\<forall> x. immanent x \<longrightarrow> \<not> changesPatient x"
    "\<forall> x. transitive x \<longrightarrow> changesPatient x"
  shows "changesPatient execution \<and> \<not> changesPatient plan \<and> \<not> (\<forall> x. act x \<longrightarrow> changesPatient x)"
  using assms by auto

lemma eleazars_present_resolution_can_have_a_future_action_as_its_object_before_that_action_exists:
  fixes deed :: "'kind"
    and resolves doneNow existsNow sentNow :: "'kind \<Rightarrow> bool"
  assumes "resolves deed"
    "\<not> existsNow deed"
    "\<forall> x. sentNow x \<longrightarrow> existsNow x"
    "\<forall> x. doneNow x \<longrightarrow> existsNow x"
  shows "(resolves deed \<and> \<not> doneNow deed) \<and> \<not> sentNow deed \<and> \<not> (\<forall> x. resolves x \<longrightarrow> existsNow x)"
  using assms by auto

lemma preparing_to_give_locates_the_plan_in_the_agent_even_before_a_patient_has_been_disposed:
  fixes agent recipient :: "'person"
    and work :: "'kind"
    and conceived belongs :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and disposed :: "'person \<Rightarrow> bool"
  assumes "conceived work agent"
    "\<forall> w x. conceived w x \<longrightarrow> belongs w x"
    "\<not> disposed recipient"
  shows "belongs work agent \<and> \<not> (\<forall> w. belongs w agent \<longrightarrow> disposed recipient)"
  using assms by auto

lemma a_cause_related_to_a_temporal_effect_need_not_share_the_effects_time:
  fixes plan grace :: "'kind"
    and eternal temporal :: "'kind \<Rightarrow> bool"
    and orderedTo :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "eternal plan"
    "temporal grace"
    "orderedTo plan grace"
    "\<forall> x. eternal x \<longrightarrow> \<not> temporal x"
  shows "\<not> temporal plan \<and> \<not> (\<forall> x y. orderedTo x y \<longrightarrow> temporal y \<longrightarrow> temporal x)"
  using assms by auto

end
