theory Aquinas_AppendixJudgmentAndInheritedLoss
  imports Aquinas_SupplementMercyAndItsConditions
begin

lemma the_common_prayer_and_its_interpretation_require_a_releasable_case:
  fixes dead :: "'kind"
    and burden relief blessed damned :: "'kind \<Rightarrow> bool"
  assumes "burden dead \<and> relief dead"
    "\<forall> k. blessed k \<longrightarrow> \<not> burden k"
    "\<forall> k. damned k \<longrightarrow> \<not> relief k"
  shows "\<not> blessed dead \<and> \<not> damned dead"
  using prayer_for_releasable_deceased_points_beyond_the_two_extreme_states[where departed=dead and needsRemission=burden and canReceive=relief and blessed=blessed and damned=damned] assms by blast

lemma two_distinct_sites_of_fault_defeat_a_universal_rule_locating_the_one_current_penalty_at_each_site:
  fixes first second current :: "'kind"
    and offense :: "'kind \<Rightarrow> bool"
  assumes "offense first"
    "offense second"
    "first \<noteq> second"
  shows "\<not> (\<forall> k. offense k \<longrightarrow> current = k)"
  using assms by auto

lemma a_subjects_rank_and_the_respect_in_which_penalty_is_due_can_have_different_locations:
  fixes status fault :: "'kind"
    and location :: "'kind \<Rightarrow> nat"
  assumes "location status \<noteq> location fault"
  shows "\<not> (\<forall> k. location k = location status)"
  proof
    assume all: "\<forall>k. location k = location status"
    have eq: "location fault = location status" using all by blast
    show False using assms eq by simp
  qed

lemma a_lower_postresurrection_measure_refutes_the_explanation_of_pain_by_wholeness_alone:
  fixes before after :: "nat"
    and wholeAlone :: "bool"
  assumes "wholeAlone \<longrightarrow> after < before"
    "before \<le> after"
  shows "\<not> wholeAlone"
  using assms by auto

lemma asking_for_help_against_a_penalty_defeats_the_ascription_of_complete_ignorance_of_release:
  fixes soul :: "'person"
    and asks recognizes :: "'person \<Rightarrow> bool"
  assumes "asks soul"
    "\<forall> p. asks p \<longrightarrow> recognizes p"
  shows "\<exists> p. recognizes p \<and> asks p"
  using assms by auto

lemma an_angelic_action_during_the_earthly_contest_does_not_extend_that_office_to_posthumous_purification:
  fixes earthly later :: "'kind"
    and angelActs :: "'kind \<Rightarrow> bool"
  assumes "angelActs earthly"
    "\<not> angelActs later"
  shows "earthly \<noteq> later \<and> \<not> (\<forall> k. angelActs k)"
  using assms by auto

lemma sleep_can_suspend_an_act_while_preserving_its_root_and_the_unremitted_fault:
  fixes sleeper :: "'person"
    and acts roots repents remitted :: "'person \<Rightarrow> bool"
  assumes "\<not> acts sleeper \<and> roots sleeper"
    "\<not> repents sleeper"
    "\<forall> p. remitted p \<longrightarrow> repents p"
  shows "(\<exists> p. \<not> acts p \<and> roots p) \<and> \<not> remitted sleeper"
  using assms by auto

lemma voluntarily_taking_pleasure_in_a_lesser_good_does_not_yet_make_it_the_ultimate_end:
  fixes act :: "'kind"
    and pleased finalEnd mortal :: "'kind \<Rightarrow> bool"
  assumes "pleased act \<and> \<not> finalEnd act"
    "\<forall> k. mortal k \<longrightarrow> finalEnd k"
  shows "\<not> mortal act \<and> \<not> (\<forall> k. pleased k \<longrightarrow> mortal k)"
  using assms by auto

lemma the_accepted_account_limits_expiation_to_guilt_compatible_with_grace:
  fixes venial mortal :: "'kind"
    and compatible expiable :: "'kind \<Rightarrow> bool"
  assumes "compatible venial"
    "\<not> compatible mortal"
    "\<forall> k. expiable k \<longleftrightarrow> compatible k"
  shows "expiable venial \<and> \<not> expiable mortal"
  using assms by auto

lemma reading_every_supplicium_as_sensible_applies_the_cited_sentence_to_bodily_pain:
  fixes childPenalty :: "'kind"
    and calledSupplicium lasts sensory :: "'kind \<Rightarrow> bool"
  assumes "calledSupplicium childPenalty \<and> lasts childPenalty"
    "\<forall> k. calledSupplicium k \<longrightarrow> sensory k"
  shows "sensory childPenalty \<and> lasts childPenalty"
  using assms by auto

lemma ranking_fault_by_loss_of_grace_would_transfer_the_venial_penalty_under_an_upward_closure_rule:
  fixes venial inherited :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and sensory :: "'kind \<Rightarrow> bool"
  assumes "rank venial < rank inherited"
    "sensory venial"
    "\<forall> x y. rank x < rank y \<longrightarrow> sensory x \<longrightarrow> sensory y"
  shows "sensory inherited"
  using assms by auto

lemma a_monotone_rule_for_sensible_pain_across_death_would_propagate_its_earthly_instance:
  fixes earthly later :: "nat"
  assumes "0 < earthly"
    "earthly \<le> later"
  shows "0 < later"
  using assms by auto

lemma transferring_the_consequence_of_actual_turning_to_concupiscence_requires_a_common_ground:
  fixes actual disposition :: "'kind"
    and sameGround sensory :: "'kind \<Rightarrow> bool"
  assumes "sameGround actual \<and> sameGround disposition"
    "\<forall> k. sameGround k \<longrightarrow> sensory k"
  shows "sensory actual \<and> sensory disposition"
  using assms by auto

lemma the_objectors_exhaustive_division_still_needs_an_active_cause_in_the_passible_branch:
  fixes passible glorious originalJustice active suffers :: "bool"
  assumes "passible \<or> glorious \<or> originalJustice"
    "\<not> glorious \<and> \<not> originalJustice"
    "active"
    "passible \<longrightarrow> active \<longrightarrow> suffers"
  shows "passible \<and> suffers"
  using assms by auto

lemma revelations_measure_and_the_ethics_on_pleasure_exclude_a_sensible_penalty_without_personal_operation:
  fixes child :: "'person"
    and acts delights sensory :: "'person \<Rightarrow> bool"
  assumes "\<not> acts child"
    "\<forall> p. delights p \<longrightarrow> acts p"
    "\<forall> p. sensory p \<longrightarrow> delights p"
  shows "\<not> delights child \<and> \<not> sensory child"
  using assms by auto

lemma the_comparison_taken_from_chrysostom_yields_grief_only_if_its_scope_includes_the_children:
  fixes child :: "'person"
    and lacks :: "'person \<Rightarrow> bool"
    and fire grief :: "'person \<Rightarrow> nat"
  assumes "lacks child"
    "\<forall> p. lacks p \<longrightarrow> fire p < grief p"
  shows "0 < grief child"
  using assms by auto

lemma treating_the_wish_for_vision_as_complete_supplies_the_middle_term_for_grief:
  fixes right wishes absent grieves :: "bool"
  assumes "right"
    "right \<longrightarrow> wishes"
    "absent"
    "wishes \<longrightarrow> absent \<longrightarrow> grieves"
  shows "wishes \<and> grieves"
  using assms by auto

lemma innocent_loss_of_inheritance_is_a_counterexample_to_the_proposed_explanation_by_absence_of_fault:
  fixes heir :: "'person"
    and responsible grieves :: "'person \<Rightarrow> bool"
  assumes "\<not> responsible heir \<and> grieves heir"
  shows "\<not> (\<forall> p. \<not> responsible p \<longrightarrow> \<not> grieves p)"
  using assms by auto

lemma a_quantitative_symmetry_between_christ_and_adam_would_transfer_a_positive_effect:
  fixes benefit sorrow :: "nat"
  assumes "0 < benefit"
    "sorrow = benefit"
  shows "0 < sorrow"
  using assms by auto

lemma natural_knowledge_and_love_yield_grief_only_under_the_assumption_of_entire_absence:
  fixes knows loves absent grief :: "bool"
  assumes "knows"
    "knows \<longrightarrow> loves"
    "absent"
    "loves \<longrightarrow> absent \<longrightarrow> grief"
  shows "loves \<and> grief"
  using assms by auto

lemma the_first_opinion_requires_ignorance_of_a_good_within_the_reach_of_the_separated_reason:
  fixes loss :: "'kind"
    and accessible knows :: "'kind \<Rightarrow> bool"
  assumes "accessible loss"
    "\<forall> k. accessible k \<longrightarrow> knows k"
  shows "knows loss \<and> \<not> (\<forall> k. accessible k \<longrightarrow> \<not> knows k)"
  using assms by auto

lemma the_second_opinions_mitigated_grief_conflicts_with_the_severity_it_assigns_to_an_irrecoverable_loss:
  fixes grief mildBound :: "nat"
    and feels :: "bool"
  assumes "grief \<le> mildBound"
    "feels \<longrightarrow> mildBound < grief"
  shows "\<not> feels"
  using assms by auto

lemma absence_of_personal_delight_removes_the_common_ground_of_external_and_internal_penal_pain:
  fixes personalDelight outward inward :: "bool"
  assumes "\<not> personalDelight"
    "(outward \<or> inward) \<longrightarrow> personalDelight"
  shows "\<not> outward \<and> \<not> inward"
  using assms by auto

end
