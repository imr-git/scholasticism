theory Aquinas_ErasureAndTheKnowledgeOfDatedEvents
  imports Aquinas_NatureGraceAndTheEndOfEnrollment
begin

lemma unchanging_foreknowledge_protects_a_strict_entry_when_its_content_is_a_fixed_election:
  fixes early late :: "'kind"
    and registered elected :: "'kind \<Rightarrow> bool"
  assumes "registered early"
    "\<forall> t. registered t \<longleftrightarrow> elected t"
    "\<forall> s t. elected s \<longrightarrow> elected t"
  shows "registered late \<and> \<not> (elected early \<and> \<not> registered late)"
  using assms by auto

lemma the_invariance_of_a_subject_would_make_every_recorded_condition_invariant_only_under_a_mode_transfer:
  fixes early late :: "'kind"
    and book :: "'person"
    and fixed :: "'person \<Rightarrow> bool"
    and written :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fixed book"
    "written book early"
    "\<forall> b s t. fixed b \<longrightarrow> written b s \<longrightarrow> written b t"
  shows "written book late \<and> \<not> (written book early \<and> \<not> written book late)"
  using assms by auto

lemma erasure_is_impossible_if_every_loss_would_require_some_new_enrollment_and_no_new_enrollment_is_possible:
  fixes erased newlyWritten :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. erased x \<longrightarrow> (\<exists> y. newlyWritten y)"
    "\<forall> y. \<not> newlyWritten y"
  shows "\<not> (\<exists> x. erased x)"
  using assms by auto

lemma the_psalms_parallel_clauses_link_erasure_with_absence_from_the_righteous_without_entailing_prior_final_election:
  fixes person :: "'kind"
    and thoughtEnrolled nowAbsent earlierStrict laterStrict :: "'kind \<Rightarrow> bool"
  assumes "thoughtEnrolled person"
    "nowAbsent person"
    "\<forall> x. nowAbsent x \<longrightarrow> \<not> laterStrict x"
    "\<forall> x. earlierStrict x \<longrightarrow> laterStrict x"
  shows "thoughtEnrolled person \<and> \<not> earlierStrict person \<and> \<not> laterStrict person"
  using assms by auto

lemma an_observer_can_discover_a_mistake_about_election_without_any_change_in_the_persons_strict_entry:
  fixes early late :: "'kind"
    and believed strict :: "'kind \<Rightarrow> bool"
  assumes "believed early"
    "\<not> believed late"
    "\<not> strict early"
    "\<forall> s t. strict s \<longleftrightarrow> strict t"
  shows "early \<noteq> late \<and> \<not> strict late \<and> \<not> (\<forall> t. believed t \<longrightarrow> strict t)"
  using assms by auto

lemma the_promise_to_the_victor_and_real_grace_allow_a_real_qualified_erasure_without_erasing_the_strict_election:
  fixes person :: "'person"
    and early late :: "'kind"
    and grace conditional :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and elect strict :: "'person \<Rightarrow> bool"
  assumes "grace person early"
    "\<not> grace person late"
    "\<forall> p t. conditional p t \<longleftrightarrow> grace p t"
    "\<forall> p. strict p \<longleftrightarrow> elect p"
  shows "conditional person early \<and> \<not> conditional person late \<and> (strict person \<longleftrightarrow> elect person) \<and> early \<noteq> late"
  proof -
  have h: "conditional person early \<and> \<not> conditional person late \<and> (strict person \<longleftrightarrow> elect person)" by (rule qualified_erasure_with_an_unchanging_register[OF assms])
  have d: "early \<noteq> late" using assms(1,2) by auto
  show ?thesis using h d by blast
qed

lemma present_righteousness_can_ground_a_true_entry_at_one_time_without_guaranteeing_perseverance:
  fixes disciple :: "'kind"
    and justNow charity perseveres finallyGood presentEntry :: "'kind \<Rightarrow> bool"
  assumes "justNow disciple"
    "\<forall> p. justNow p \<longrightarrow> charity p"
    "\<not> finallyGood disciple"
    "\<forall> p. perseveres p \<longrightarrow> finallyGood p"
    "\<forall> p. charity p \<longrightarrow> presentEntry p"
  shows "(presentEntry disciple \<and> \<not> perseveres disciple) \<and> \<not> (\<forall> p. presentEntry p \<longrightarrow> perseveres p)"
  using being_good_for_a_time_does_not_entail_final_perseverance[where disciple=disciple and presentJust=justNow and charityNow=charity and perseveres=perseveres and finalGood=finallyGood, OF assms(1-4)] assms(3-5) by blast

lemma knowing_a_dated_change_in_grace_without_error_leaves_no_stage_at_which_its_former_date_is_forgotten:
  fixes early late :: "'kind"
    and hasGrace :: "'kind \<Rightarrow> bool"
    and represented :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "hasGrace early"
    "\<not> hasGrace late"
    "\<forall> s t. represented s t \<longleftrightarrow> hasGrace t"
  shows "(\<forall> s. represented s early \<and> \<not> represented s late) \<and> \<not> (\<exists> s. \<not> represented s early)"
  using a_changing_series_of_created_events_can_be_known_without_a_change_in_the_knowledge_of_any_dated_event[where earlier=early and later=late and occurs=hasGrace and represented=represented, OF assms] by blast

lemma the_same_immanent_representation_is_compatible_with_a_change_in_the_conditional_relation_it_represents:
  fixes before after :: "'person"
    and hasGrace :: "'person \<Rightarrow> bool"
    and representation :: "'person \<Rightarrow> 'kind"
  assumes "hasGrace before \<and> \<not> hasGrace after"
    "representation before = representation after"
  shows "representation before = representation after \<and> \<not> (\<forall> s t. representation s = representation t \<longrightarrow> (hasGrace s \<longleftrightarrow> hasGrace t))"
  proof -
  have rel: "\<not> hasGrace after \<and> hasGrace before" using assms(1) by blast
  have eq: "representation after = representation before" using assms(2) by simp
  show ?thesis using change_of_an_exterior_correlative_does_not_force_change_in_an_immanent_act_or_representation[where before=after and after=before and exteriorRelation=hasGrace and intelligiblePresence=representation, OF rel eq] assms(2) by blast
qed

lemma qualified_enrollment_can_begin_anew_after_loss_and_both_dated_transitions_can_be_foreknown:
  fixes first middle last :: "'kind"
    and grace entry knownAsSigned :: "'kind \<Rightarrow> bool"
  assumes "grace first"
    "\<not> grace middle"
    "grace last"
    "\<forall> t. entry t \<longleftrightarrow> grace t"
    "\<forall> t. knownAsSigned t \<longleftrightarrow> entry t"
  shows "(entry first \<and> \<not> entry middle \<and> entry last) \<and> (knownAsSigned first \<and> \<not> knownAsSigned middle \<and> knownAsSigned last)"
  using assms by auto

end
