theory Aquinas_SupplementTimeAndIgnorance
  imports Aquinas_SupplementMediationAndSign
begin

lemma greater_affinity_would_transfer_timing_only_under_the_objections_rule_ordering_affinity_and_delay:
  fixes head other :: "nat"
    and affinity delay :: "nat \<Rightarrow> nat"
  assumes "affinity other \<le> affinity head"
      "(\<forall> x y. affinity x \<le> affinity y \<longrightarrow> delay x \<le> delay y)"
      "delay head = 0"
  shows "delay other = 0"
  proof -
    have "delay other \<le> delay head" using assms(1) assms(2)[rule_format, of other head] by simp
    with assms(3) show ?thesis by simp
  qed

lemma one_early_privilege_does_not_entail_a_monotone_order_of_resurrection_by_merit:
  fixes privileged other :: "'e"
    and highMerit early :: "'e \<Rightarrow> bool"
  assumes "highMerit privileged \<and> early privileged"
      "highMerit other \<and> \<not> early other"
  shows "((\<exists> x. highMerit x \<and> early x)) \<and> \<not> ((\<forall> x. highMerit x \<longrightarrow> early x))"
  using assms by blast

lemma chronological_privilege_in_the_old_dispensation_transfers_to_the_new_only_if_the_old_instance_was_privileged_for_its_own_sake:
  fixes old new :: "'e"
    and better :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and priorRising :: "'e \<Rightarrow> bool"
  assumes "better new old"
      "priorRising old"
      "(\<forall> x y. better x y \<longrightarrow> priorRising y \<longrightarrow> priorRising x)"
  shows "priorRising new"
  using assms by blast

lemma a_positive_interval_between_two_proposed_bodily_resurrections_would_exclude_their_simultaneity:
  fixes first second :: "nat"
  assumes "second = first + 1000"
  shows "first < second \<and> first \<noteq> second"
  using assms by arith

lemma the_sleep_of_death_lasts_until_the_worlds_end_under_the_chosen_reading_of_jobs_until_clause:
  fixes rise heavenlyEnd :: "nat"
  assumes "heavenlyEnd \<le> rise"
  shows "\<not> rise < heavenlyEnd"
  using assms by arith

lemma a_common_time_of_full_glory_and_the_coincidence_of_glory_with_rising_give_a_common_time_of_rising:
  fixes rise glory :: "'e \<Rightarrow> nat"
    and commonTime :: "nat"
  assumes "(\<forall> x. glory x = commonTime)"
      "(\<forall> x. rise x = glory x)"
  shows "(\<forall> x y. rise x = rise y)"
  using assms by metis

lemma if_immortal_rising_excludes_an_ongoing_celestial_order_then_no_time_before_its_assigned_end_can_be_the_common_resurrection:
  fixes ending :: "nat"
    and ordinaryOrder immortalRising :: "nat \<Rightarrow> bool"
  assumes "(\<forall> t. t < ending \<longrightarrow> ordinaryOrder t)"
      "(\<forall> t. ordinaryOrder t \<longrightarrow> \<not> immortalRising t)"
  shows "(\<forall> t. immortalRising t \<longrightarrow> ending \<le> t)"
  using assms by (metis not_le)

lemma an_exemplar_that_causes_other_restorations_can_precede_them_while_the_members_lack_that_causal_role:
  fixes head member other :: "'e"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and timeOf :: "'e \<Rightarrow> nat"
  assumes "causes head other"
      "\<not> causes member other"
      "(\<forall> x y. causes x y \<longrightarrow> timeOf x < timeOf y)"
  shows "timeOf head < timeOf other \<and> head \<noteq> member"
  using assms by auto

lemma a_privilege_granted_to_one_member_does_not_establish_a_claim_by_conformity_for_every_member:
  fixes earlyMember ordinary :: "'e"
    and conforms prior :: "'e \<Rightarrow> bool"
  assumes "conforms earlyMember \<and> prior earlyMember"
      "conforms ordinary \<and> \<not> prior ordinary"
  shows "((\<exists> m. conforms m \<and> prior m)) \<and> \<not> ((\<forall> m. conforms m \<longrightarrow> prior m))"
  using assms by blast

lemma narration_in_advance_can_reverse_the_order_of_mention_without_reversing_the_order_of_immortal_rising:
  fixes christ saints :: "nat"
    and mentioned actual :: "nat \<Rightarrow> nat"
  assumes "mentioned saints < mentioned christ"
      "actual christ < actual saints"
  shows "\<not> ((\<forall> x y. mentioned x < mentioned y \<longrightarrow> actual x < actual y))"
  proof
    assume h: "\<forall>x y. mentioned x < mentioned y \<longrightarrow> actual x < actual y"
    have "actual saints < actual christ" using h assms(1) by blast
    with assms(2) show False by arith
  qed

lemma the_square_and_cube_of_ten_are_distinct_facts_from_the_exegetical_use_of_the_thousand_as_a_totality:
  fixes calendarSpan :: "nat"
  assumes "calendarSpan = 10 * 10 * 10"
  shows "calendarSpan = 1000 \<and> 10 * (10 :: nat) = 100"
  using assms by simp

lemma a_known_beginning_determines_an_end_when_and_only_insofar_as_the_duration_is_also_fixed:
  fixes start d1 d2 :: "nat"
  assumes "d1 \<noteq> d2"
  shows "start + d1 \<noteq> start + d2"
  using assms by simp

lemma a_numeral_and_a_day_for_year_rule_underdetermine_the_terminal_date_if_the_start_of_the_count_varies:
  fixes firstStart otherStart :: "nat"
  assumes "firstStart \<noteq> otherStart"
  shows "firstStart + 1260 \<noteq> otherStart + 1260"
  using assms by simp

lemma a_typological_correspondence_does_not_transfer_period_length_without_a_further_measure_preserving_condition:
  fixes earlier later :: "'e"
    and figures :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and years :: "'e \<Rightarrow> nat"
  assumes "figures earlier later"
      "years earlier \<noteq> years later"
  shows "\<not> ((\<forall> x y. figures x y \<longrightarrow> years x = years y))"
  using assms by blast

lemma superiority_of_angelic_knowledge_in_both_proposed_channels_excludes_human_knowledge_when_the_angels_lack_the_date:
  fixes humanNatural humanRevealed angelKnows :: "bool"
  assumes "(humanNatural \<longrightarrow> angelKnows) \<and> (humanRevealed \<longrightarrow> angelKnows)"
      "\<not> angelKnows"
  shows "\<not> (humanNatural \<or> humanRevealed)"
  using assms by blast

lemma a_later_claim_to_knowledge_is_excluded_on_the_premise_that_the_apostles_had_at_least_as_much_access:
  fixes apostles later :: "'e"
    and knows :: "'e \<Rightarrow> bool"
  assumes "knows later \<longrightarrow> knows apostles"
      "\<not> knows apostles"
  shows "\<not> knows later"
  using assms by blast

definition observed_phase_until :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat option" where
 "observed_phase_until phase stop t = (if t < stop then Some (phase t) else None)"

lemma agreement_on_every_observation_before_today_does_not_determine_a_future_stop_in_a_periodic_process:
  fixes today firstStop laterStop :: "nat"
    and phase :: "nat \<Rightarrow> nat"
  assumes "today < firstStop"
      "firstStop < laterStop"
  shows "((\<forall> t. t \<le> today \<longrightarrow> observed_phase_until phase firstStop t = observed_phase_until phase laterStop t)) \<and> observed_phase_until phase firstStop firstStop \<noteq> observed_phase_until phase laterStop firstStop"
  using assms by (auto simp: observed_phase_until_def)

lemma two_intervals_measured_from_the_same_origin_can_have_different_ends_when_the_measure_of_duration_is_undisclosed:
  fixes start short long :: "nat"
  assumes "short < long"
  shows "start + short < start + long"
  using assms by simp

lemma a_duration_for_the_persecution_does_not_give_the_interval_from_today_to_its_onset:
  fixes beginA beginB duration :: "nat"
  assumes "beginA < beginB"
  shows "beginA + duration < beginB + duration"
  using assms by simp

lemma some_successful_typological_conjectures_are_compatible_with_false_conjectures_by_the_same_procedure:
  fixes hit miss :: "'e"
    and conjectured accurate :: "'e \<Rightarrow> bool"
  assumes "(conjectured hit \<and> accurate hit) \<and> (conjectured miss \<and> \<not> accurate miss)"
  shows "((\<exists> x. conjectured x \<and> accurate x)) \<and> \<not> ((\<forall> x. conjectured x \<longrightarrow> accurate x))"
  using assms by blast

end
