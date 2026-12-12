theory Aquinas_ImmediateDesignAndTheWorkOfMinisters
  imports Aquinas_ProvidenceOverIndividualsAndParticularCauses
begin

lemma the_presence_of_royal_ministers_excludes_direct_planning_only_if_delegation_displaces_the_rulers_knowledge:
  fixes act :: "'kind"
    and ministerExecutes initiallyPlanned :: "'kind \<Rightarrow> bool"
  assumes "ministerExecutes act"
    "\<forall> a. ministerExecutes a \<longrightarrow> \<not> initiallyPlanned a"
  shows "\<not> (\<forall> a. initiallyPlanned a)"
  using assms by auto

lemma a_real_secondary_cause_would_exclude_direct_provision_only_if_each_event_could_have_just_one_source_of_order:
  fixes cause :: "'kind"
    and work :: "'person"
    and effects :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and directlyPlanned :: "'person \<Rightarrow> bool"
  assumes "effects cause work"
    "\<forall> a x. directlyPlanned x \<longrightarrow> \<not> effects a x"
  shows "\<not> directlyPlanned work"
  using assms by auto

lemma an_opportunity_cost_for_finite_attention_cannot_exclude_divine_knowledge_without_a_transfer_to_the_divine_knower:
  fixes object :: "'kind"
    and harmfulToAttend knowsGod directlyProvides :: "'kind \<Rightarrow> bool"
  assumes "harmfulToAttend object"
    "\<forall> x. harmfulToAttend x \<longrightarrow> \<not> knowsGod x"
    "\<forall> x. directlyProvides x \<longrightarrow> knowsGod x"
  shows "\<not> directlyProvides object"
  using assms by auto

lemma job_and_gregory_exclude_a_replacement_for_the_creators_government_of_the_world:
  fixes world :: "'kind"
    and createdByGod ruledByGod independentSubstitute :: "'kind \<Rightarrow> bool"
  assumes "createdByGod world"
    "\<forall> x. createdByGod x \<longrightarrow> ruledByGod x"
    "\<forall> x. ruledByGod x \<longrightarrow> \<not> independentSubstitute x"
  shows "ruledByGod world \<and> \<not> independentSubstitute world"
  using assms by auto

lemma the_created_agents_capacity_for_a_particular_work_can_be_planned_in_the_very_order_it_executes:
  fixes isEffect inPlan :: "'person \<Rightarrow> bool"
    and granted achieves :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x. isEffect x \<longrightarrow> inPlan x"
    "\<exists> c x. isEffect x \<and> granted c x"
    "\<forall> c x. granted c x \<longrightarrow> achieves c x"
  shows "(\<exists> x c. inPlan x \<and> granted c x \<and> achieves c x) \<and> \<not> (\<forall> x c. inPlan x \<longrightarrow> \<not> achieves c x)"
  using direct_planning_and_mediated_execution[where effect=isEffect and inPlan=inPlan and empowered=granted and effects=achieves, OF assms] by blast

lemma dependence_of_the_two_lower_providences_on_the_first_does_not_identify_their_distinct_assignments:
  fixes universal individual action :: "'person"
    and first heavenly daemon :: "'kind"
    and entrusted :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and appointedBy :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "entrusted first universal \<and> entrusted heavenly individual \<and> entrusted daemon action"
    "appointedBy heavenly first \<and> appointedBy daemon first"
  shows "(\<exists> p. appointedBy p first \<and> entrusted p individual) \<and> (\<exists> p. appointedBy p first \<and> entrusted p action) \<and> entrusted first universal"
  using assms by auto

lemma a_ruler_who_plans_the_work_executed_by_a_minister_has_no_defect_of_ignorance_on_that_account:
  fixes work :: "'kind"
    and assigned knowsInDetail doneByMinister :: "'kind \<Rightarrow> bool"
  assumes "knowsInDetail work"
    "assigned work"
    "\<forall> x. assigned x \<longrightarrow> doneByMinister x"
  shows "\<not> (\<forall> x. doneByMinister x \<longrightarrow> \<not> knowsInDetail x)"
  using assms by auto

lemma direct_design_and_created_execution_have_a_common_witness_in_the_same_effect:
  fixes isEffect inPlan :: "'person \<Rightarrow> bool"
    and granted achieves :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x. isEffect x \<longrightarrow> inPlan x"
    "\<exists> c x. isEffect x \<and> granted c x"
    "\<forall> c x. granted c x \<longrightarrow> achieves c x"
  shows "\<exists> e. inPlan e \<and> (\<exists> c. achieves c e)"
  using the_created_agents_capacity_for_a_particular_work_can_be_planned_in_the_very_order_it_executes[where isEffect=isEffect and inPlan=inPlan and granted=granted and achieves=achieves, OF assms] by blast

lemma neither_divided_attention_nor_moral_corruption_excludes_an_object_from_a_single_immutable_divine_act_of_knowing:
  fixes low :: "'kind"
    and displaces corrupts unsuitableForThoseReasons :: "'kind \<Rightarrow> bool"
  assumes "\<not> displaces low"
    "\<not> corrupts low"
    "\<forall> x. unsuitableForThoseReasons x \<longrightarrow> displaces x \<or> corrupts x"
  shows "\<not> unsuitableForThoseReasons low"
  using assms by auto

end
