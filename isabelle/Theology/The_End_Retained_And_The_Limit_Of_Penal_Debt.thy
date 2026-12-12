theory The_End_Retained_And_The_Limit_Of_Penal_Debt
  imports Duration_Severity_And_The_Privation_Of_An_Infinite_Good
begin

lemma the_finitude_of_each_created_choice_excludes_distinct_durations_of_debt_only_if_that_finitude_exhausts_the_measure:
  fixes first second :: "'a"
    and finite :: "'a \<Rightarrow> bool"
    and duration :: "'a \<Rightarrow> 'd"
  assumes "finite first \<and> finite second"
    "\<forall> a b. finite a \<longrightarrow> finite b \<longrightarrow> duration a = duration b"
  shows "duration first = duration second"
  using assms by metis

lemma two_finite_choices_can_differ_in_whether_they_abandon_the_last_end_or_only_disorder_a_subordinate_good:
  fixes grave light :: "'a"
    and finite averts retains :: "'a \<Rightarrow> bool"
  assumes "finite grave \<and> finite light"
    "averts grave"
    "retains light"
    "\<forall> a. retains a \<longrightarrow> \<not> averts a"
  shows "(finite grave \<and> finite light \<and> averts grave \<and> \<not> averts light) \<and> grave \<noteq> light"
  using assms by metis

lemma the_argument_from_the_mildest_punishment_to_the_duration_of_every_other_debt_requires_duration_to_increase_with_gravity:
  fixes original other :: "'f"
    and noGraver :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and enduring :: "'f \<Rightarrow> bool"
  assumes "noGraver original other"
    "enduring original"
    "\<forall> a b. noGraver a b \<longrightarrow> enduring a \<longrightarrow> enduring b"
  shows "enduring other"
  using assms by blast

lemma the_absence_of_a_condition_for_remission_can_explain_nonremission_independently_of_the_gravity_assigned_to_an_offense:
  fixes subject :: "'p"
    and mild grace forgiven :: "'p \<Rightarrow> bool"
  assumes "mild subject"
    "\<not> grace subject"
    "\<forall> p. forgiven p \<longrightarrow> grace p"
  shows "(mild subject \<and> \<not> forgiven subject) \<and> \<not> (\<forall> p. mild p \<longrightarrow> forgiven p)"
  using assms by blast

lemma transferring_the_duration_of_an_unremitted_combination_to_a_lesser_fault_alone_requires_invariance_under_removal_of_the_other_fault:
  fixes together alone :: "'s"
    and sameLesser :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and enduring :: "'s \<Rightarrow> bool"
  assumes "sameLesser together alone"
    "enduring together"
    "\<forall> s t. sameLesser s t \<longrightarrow> enduring s \<longrightarrow> enduring t"
  shows "enduring alone"
  using assms by blast

lemma a_grade_shared_by_two_offenses_can_leave_their_duration_different_when_remissibility_differs:
  fixes first second :: "'s"
    and grade :: "'s \<Rightarrow> 'g"
    and remitted enduring :: "'s \<Rightarrow> bool"
  assumes "grade first = grade second"
    "enduring first"
    "remitted second"
    "\<forall> s. remitted s \<longrightarrow> \<not> enduring s"
  shows "(enduring first \<and> \<not> enduring second) \<and> \<not> (\<forall> a b. grade a = grade b \<longrightarrow> enduring a \<longrightarrow> enduring b)"
  using assms by metis

lemma gregorys_case_of_a_lighter_fault_remitted_after_death_excludes_the_claim_that_every_sin_has_enduring_penalty:
  fixes fault :: "'f"
    and lesser forgivenLater enduring :: "'f \<Rightarrow> bool"
  assumes "lesser fault \<and> forgivenLater fault"
    "\<forall> f. forgivenLater f \<longrightarrow> \<not> enduring f"
  shows "(\<exists> f. lesser f \<and> \<not> enduring f) \<and> \<not> (\<forall> f. enduring f)"
  using assms by blast

lemma excessive_attachment_can_incur_a_temporal_debt_while_the_will_remains_unwilling_to_trade_the_last_end_for_the_created_good:
  fixes excess :: "'a"
    and retains averts eternal disordered temporal :: "'a \<Rightarrow> bool"
  assumes "retains excess"
    "\<forall> a. retains a \<longrightarrow> \<not> averts a"
    "\<forall> a. eternal a \<longrightarrow> averts a"
    "disordered excess"
    "\<forall> a. disordered a \<longrightarrow> \<not> eternal a \<longrightarrow> temporal a"
  shows "(temporal excess \<and> \<not> eternal excess) \<and> \<not> (\<forall> a. disordered a \<longrightarrow> eternal a)"
proof -
 note n = a_disorder_preserving_the_end_has_no_eternal_debt[where retainsEnd=retains and aversion=averts and eternalDebt=eternal and a=excess, OF assms(1-3)]
 from n assms(4,5) show ?thesis by blast
qed

end
