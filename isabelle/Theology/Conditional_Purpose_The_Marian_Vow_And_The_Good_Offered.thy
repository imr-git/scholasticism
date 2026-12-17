theory Conditional_Purpose_The_Marian_Vow_And_The_Good_Offered
  imports Vows_And_Promise Jerome_On_Before_Until_Firstborn_And_Brethren
begin

lemma the_objection_from_deuteronomys_promise_needs_a_universal_duty_to_leave_descendants:
  fixes dutyToPropagate vowsContrary lawfullyVows :: "'p \<Rightarrow> bool"
    and mary :: "'p"
  assumes "dutyToPropagate mary"
    "vowsContrary mary"
    "\<forall> p. dutyToPropagate p \<longrightarrow> vowsContrary p \<longrightarrow> \<not> lawfullyVows p"
  shows "\<not> lawfullyVows mary"
  using assms by blast

lemma marys_submission_to_divine_disposal_and_later_absolute_vow_are_distinct_commitments:
  fixes mary :: "'p"
    and purpose submits desiresUnion instruction complies :: "'p \<Rightarrow> bool"
    and laterVow knownPleasing :: "bool"
  assumes "purpose mary"
    "submits mary"
    "\<forall> p. submits p \<longrightarrow> instruction p \<longrightarrow> complies p"
    "\<not> desiresUnion mary"
    "knownPleasing"
    "knownPleasing \<longrightarrow> laterVow"
  shows "((purpose mary \<and> (instruction mary \<longrightarrow> complies mary)) \<and> laterVow) \<and> \<not> (\<forall> p. submits p \<longrightarrow> desiresUnion p)"
proof -
  have prior: "(purpose mary \<and> (instruction mary \<longrightarrow> complies mary)) \<and> \<not> (\<forall>p. submits p \<longrightarrow> desiresUnion p)"
    by (rule the_conditional_marian_disposition_to_obey_a_divine_command_can_coexist_with_a_present_purpose_of_virginity[where mary=mary and willsVirginity=purpose and acceptsDivineDisposition=submits and desiresIntercourse=desiresUnion and divineInstruction=instruction and complies=complies, OF assms(1-4)])
  from prior assms(5,6) show ?thesis by blast
qed

lemma locating_the_perfection_of_the_counsels_in_christ_excludes_anticipation_only_if_every_beginning_is_already_that_perfection:
  fixes observes fully :: "'p \<Rightarrow> bool"
    and mary :: "'p"
  assumes "\<not> fully mary"
    "\<forall> p. observes p \<longrightarrow> fully p"
  shows "\<not> observes mary"
  using assms by blast

lemma the_beginning_of_grace_in_mary_and_its_fullness_in_christ_leave_room_for_an_anticipation_of_counsel:
  fixes beginningGrace beginsCounsel fullness :: "'p \<Rightarrow> bool"
    and mary christ :: "'p"
  assumes "beginningGrace mary \<and> \<not> fullness mary"
    "fullness christ"
    "\<forall> p. beginningGrace p \<longrightarrow> beginsCounsel p"
  shows "(beginsCounsel mary \<and> fullness christ) \<and> \<not> (\<forall> p. beginsCounsel p \<longrightarrow> fullness p)"
  using assms by blast

lemma the_objection_based_on_betrothal_excludes_an_absolute_vow_in_force_at_that_time:
  fixes betrothed absoluteVow condemned :: "'t \<Rightarrow> bool"
    and thenTime :: "'t"
  assumes "betrothed thenTime"
    "\<not> condemned thenTime"
    "\<forall> t. absoluteVow t \<longrightarrow> betrothed t \<longrightarrow> condemned t"
  shows "\<not> absoluteVow thenTime"
  using assms by blast

lemma the_prior_reserve_and_the_spouses_later_common_assent_block_the_extension_of_the_marriage_objection_across_both_times:
  fixes earlier later :: "'t"
    and desires absoluteVow jointVow :: "'t \<Rightarrow> bool"
  assumes "desires earlier"
    "\<not> absoluteVow earlier"
    "jointVow later"
    "\<forall> t. jointVow t \<longrightarrow> absoluteVow t"
  shows "(desires earlier \<and> \<not> absoluteVow earlier) \<and> (absoluteVow later \<and> \<not> (\<forall> t. \<not> absoluteVow t))"
proof -
  have stages: "(desires earlier \<and> \<not> absoluteVow earlier) \<and> absoluteVow later"
    by (rule a_prior_desire_and_a_later_joint_vow_are_compatible[where earlier=earlier and later=later and desiresVirginity=desires and unconditionalVow=absoluteVow and jointVow=jointVow, OF assms])
  from stages show ?thesis by blast
qed

lemma augustine_reads_marys_question_about_the_manner_of_conception_as_evidence_of_a_prior_purpose:
  fixes asked priorResolve :: "'p \<Rightarrow> bool"
    and mary :: "'p"
  assumes "asked mary"
    "\<forall> p. \<not> priorResolve p \<longrightarrow> \<not> asked p"
  shows "priorResolve mary"
  using assms by blast

lemma the_added_dedication_in_a_vow_gives_a_reason_for_consecrating_the_marian_purpose:
  fixes mary :: "'x"
    and eminent fitting :: "'x \<Rightarrow> bool"
  assumes "eminent mary"
    "\<forall> x. eminent x \<longrightarrow> ((\<forall> d. dedicated_by_performance d \<longrightarrow> dedicated_under_vow d) \<and> (\<exists> d. dedicated_under_vow d \<and> \<not> dedicated_by_performance d)) \<longrightarrow> fitting x"
  shows "fitting mary"
proof -
  have comparison: "((\<forall>d. dedicated_by_performance d \<longrightarrow> dedicated_under_vow d) \<and> (\<exists>d. dedicated_under_vow d \<and> \<not> dedicated_by_performance d)) \<longrightarrow> fitting mary" using assms by blast
  from comparison a_performed_vow_dedicates_a_choice_as_well_as_an_act show ?thesis by (rule mp)
qed

end
