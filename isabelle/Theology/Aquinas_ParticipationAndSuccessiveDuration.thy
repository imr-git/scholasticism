theory Aquinas_ParticipationAndSuccessiveDuration
  imports Aquinas_EternityAndItsDefinition
begin

lemma a_plurality_of_those_called_eternal_requires_several_proper_eternities_only_on_an_injective_reading:
  fixes one two :: "'person"
    and eternityOf :: "'person \<Rightarrow> 'kind"
  assumes "one \<noteq> two"
    "\<forall> x y. eternityOf x = eternityOf y \<longrightarrow> x = y"
  shows "eternityOf one \<noteq> eternityOf two"
  using assms by auto

lemma the_name_eternal_applied_to_fire_would_yield_a_nondivine_instance_if_every_use_were_proper:
  fixes god fire :: "'kind"
    and calledEternal proper :: "'kind \<Rightarrow> bool"
  assumes "calledEternal fire"
    "fire \<noteq> god"
    "\<forall> k. calledEternal k \<longrightarrow> proper k"
  shows "\<exists> k. k \<noteq> god \<and> proper k"
  using assms by auto

lemma necessary_demonstrative_conclusions_would_supply_further_eternal_things_if_necessity_carried_independent_existence:
  fixes god truthContent :: "'kind"
    and necessary eternal :: "'kind \<Rightarrow> bool"
  assumes "necessary truthContent"
    "truthContent \<noteq> god"
    "\<forall> k. necessary k \<longrightarrow> eternal k"
  shows "\<exists> k. eternal k \<and> k \<noteq> god"
  using assms by auto

lemma jeromes_uniqueness_of_a_beginningless_being_excludes_other_properly_eternal_subjects:
  fixes god :: "'kind"
    and begins eternal :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. k \<noteq> god \<longrightarrow> begins k"
    "\<forall> k. eternal k \<longrightarrow> \<not> begins k"
  shows "\<forall> k. eternal k \<longrightarrow> k = god"
  using assms by auto

lemma long_duration_unending_existence_and_a_stable_vision_are_distinct_reasons_for_the_same_scriptural_name:
  fixes hill earth blessed :: "'kind"
    and longLived unending stableVision :: "'kind \<Rightarrow> bool"
  assumes "longLived hill \<and> \<not> unending hill"
    "unending earth \<and> \<not> stableVision earth"
    "stableVision blessed"
  shows "\<not> (\<forall> k. longLived k \<longrightarrow> unending k) \<and> \<not> (\<forall> k. unending k \<longrightarrow> stableVision k) \<and> (\<exists> k. stableVision k)"
  using assms by auto

lemma many_contemplating_subjects_can_share_numerically_one_object_of_participation:
  fixes one two :: "'person"
    and eternityOf :: "'person \<Rightarrow> 'kind"
  assumes "one \<noteq> two"
    "eternityOf one = eternityOf two"
  shows "\<not> (\<forall> x y. eternityOf x = eternityOf y \<longrightarrow> x = y)"
  using assms by auto

lemma endless_penalty_can_include_a_successive_change_of_condition:
  fixes snow heat :: "'kind"
    and condition :: "nat \<Rightarrow> 'kind"
    and strictEternity endless :: "bool"
  assumes "condition 0 = snow \<and> condition 1 = heat"
    "snow \<noteq> heat"
    "strictEternity \<longrightarrow> condition 0 = condition 1"
    "endless"
  shows "endless \<and> \<not> strictEternity"
  using assms by auto

lemma eternal_truth_in_an_intellect_does_not_produce_a_second_eternal_knower:
  fixes god :: "'person"
    and truthContent :: "'kind"
    and eternalIntellect :: "'person \<Rightarrow> bool"
    and knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> p. eternalIntellect p \<longrightarrow> p = god"
    "\<exists> p. eternalIntellect p \<and> knows p truthContent"
  shows "knows god truthContent \<and> \<not> (\<exists> p. p \<noteq> god \<and> eternalIntellect p)"
  using assms by auto

lemma the_hours_analogy_yields_part_of_eternity_only_under_a_common_genus_of_measures:
  fixes time eternity :: "'kind"
    and part :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "part eternity time \<or> part time eternity"
    "\<not> part eternity time"
  shows "part time eternity"
  using assms by auto

lemma identity_of_the_subject_of_each_now_would_identify_eternity_and_time_only_with_a_further_equivalence:
  fixes eternity now time :: "'kind"
  assumes "eternity = now"
    "now = time"
  shows "eternity = time"
  using assms by auto

lemma assigning_the_first_beings_measure_to_every_being_makes_corruptibles_the_test_case:
  fixes body eternity time :: "'kind"
    and measures :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and part :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> k. measures eternity k"
    "measures time body"
    "\<forall> p q k. measures p k \<longrightarrow> measures q k \<longrightarrow> p = q \<or> part p q"
  shows "time = eternity \<or> part time eternity"
  using assms by auto

lemma one_measure_has_successive_phases_and_the_other_excludes_them:
  fixes time eternity :: "'kind"
    and successive :: "'kind \<Rightarrow> bool"
  assumes "successive time"
    "\<not> successive eternity"
  shows "time \<noteq> eternity"
  using assms by auto

lemma a_finite_interval_can_be_measured_inside_a_series_with_no_last_revolution:
  shows "\<forall> n::nat. n < n + 1 \<and> (\<exists> m::nat. n + 1 < m)"
  by presburger

lemma a_nesting_rule_restricted_to_one_kind_of_measure_cannot_be_applied_across_the_two_kinds:
  fixes time eternity :: "'kind"
    and kindOf :: "'kind \<Rightarrow> nat"
    and both :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "both time eternity"
    "kindOf time \<noteq> kindOf eternity"
  shows "\<not> (\<forall> x y. both x y \<longrightarrow> kindOf x = kindOf y)"
  using assms by auto

lemma sameness_of_the_moving_subject_is_compatible_with_change_of_its_position:
  fixes first later :: "nat"
    and subjectAt positionAt :: "nat \<Rightarrow> 'kind"
  assumes "subjectAt first = subjectAt later"
    "positionAt first \<noteq> positionAt later"
  shows "\<not> (\<forall> s t. subjectAt s = subjectAt t \<longrightarrow> positionAt s = positionAt t)"
  using assms by auto

lemma temporary_rest_is_a_case_of_temporal_measurement_without_actual_motion:
  fixes resting :: "'kind"
    and canMove moves measuredInTime :: "'kind \<Rightarrow> bool"
  assumes "canMove resting \<and> \<not> moves resting"
    "\<forall> k. canMove k \<longrightarrow> measuredInTime k"
  shows "\<exists> k. measuredInTime k \<and> \<not> moves k"
  using assms by auto

end
