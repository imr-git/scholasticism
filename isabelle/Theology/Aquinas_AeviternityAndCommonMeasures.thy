theory Aquinas_AeviternityAndCommonMeasures
  imports Aquinas_ParticipationAndSuccessiveDuration
begin

lemma one_spirits_two_measures_coincide_only_if_the_subject_can_be_measured_in_just_one_respect:
  fixes spirit time aevum :: "'kind"
    and measures :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "measures time spirit"
    "measures aevum spirit"
    "\<forall> x y k. measures x k \<longrightarrow> measures y k \<longrightarrow> x = y"
  shows "time = aevum"
  using assms by auto

lemma aeviternity_would_be_time_if_successive_and_strictly_eternal_exhausted_the_alternatives:
  fixes aevum eternity time :: "'kind"
  assumes "aevum \<noteq> eternity"
    "aevum = eternity \<or> aevum = time"
  shows "aevum = time"
  using assms by auto

lemma identical_modal_status_of_past_and_future_being_would_rule_out_the_possible_cessation_of_a_created_spirit:
  fixes pastSettled futureSettled canCease :: "bool"
  assumes "pastSettled"
    "pastSettled \<longrightarrow> futureSettled"
    "canCease"
    "futureSettled \<longrightarrow> \<not> canCease"
  shows "False"
  using assms by auto

lemma the_objection_identifies_unbounded_future_duration_with_an_actually_infinite_created_subject:
  fixes simultaneous noTemporalEnd infiniteEssence :: "bool"
  assumes "noTemporalEnd"
    "simultaneous \<longrightarrow> noTemporalEnd \<longrightarrow> infiniteEssence"
    "\<not> infiniteEssence"
  shows "\<not> simultaneous"
  using assms by auto

lemma boethiuss_procession_of_time_from_aevum_separates_the_two_under_asymmetric_priority:
  fixes time aevum :: "'kind"
    and proceedsFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "proceedsFrom time aevum"
    "\<forall> k. \<not> proceedsFrom k k"
  shows "time \<noteq> aevum"
  using assms by auto

lemma a_difference_of_beginning_and_end_alone_cannot_characterize_aeviternity:
  fixes creature :: "'kind"
    and aeviternal hasEndpoint :: "'kind \<Rightarrow> bool"
  assumes "aeviternal creature \<and> hasEndpoint creature"
  shows "\<not> (\<forall> k. aeviternal k \<longrightarrow> \<not> hasEndpoint k)"
  using assms by auto

lemma intrinsic_before_and_after_in_the_measure_require_novelty_in_its_later_phase:
  fixes earlierLater simultaneous renewal stableMeasured :: "bool"
  assumes "earlierLater \<longrightarrow> \<not> simultaneous"
    "earlierLater \<longrightarrow> \<not> simultaneous \<longrightarrow> renewal"
    "stableMeasured \<longrightarrow> \<not> earlierLater"
  shows "(earlierLater \<longrightarrow> renewal) \<and> (stableMeasured \<longrightarrow> \<not> earlierLater)"
  using assms by auto

lemma aeviternal_being_and_a_mutable_associated_operation_exclude_both_extreme_descriptions:
  fixes spirit :: "'kind"
    and intrinsic associated :: "'kind \<Rightarrow> bool"
  assumes "\<not> intrinsic spirit"
    "associated spirit"
  shows "\<not> (\<forall> k. associated k \<longrightarrow> intrinsic k) \<and> \<not> (\<forall> k. \<not> intrinsic k \<longrightarrow> \<not> associated k)"
  using assms by auto

lemma one_spirit_can_have_a_temporal_operation_stable_natural_being_and_a_participated_vision:
  fixes affection being vision :: "'kind"
    and successive participated :: "'kind \<Rightarrow> bool"
  assumes "successive affection"
    "\<not> successive being"
    "participated vision"
  shows "affection \<noteq> being \<and> participated vision"
  using assms by auto

lemma simultaneous_possession_is_not_sufficient_for_eternity_if_accompanying_change_is_possible:
  fixes aevum :: "'kind"
    and simultaneous accompanying eternal :: "'kind \<Rightarrow> bool"
  assumes "simultaneous aevum \<and> accompanying aevum"
    "\<forall> k. eternal k \<longrightarrow> \<not> accompanying k"
  shows "\<not> (\<forall> k. simultaneous k \<longrightarrow> eternal k)"
  using assms by auto

lemma two_possible_histories_can_share_an_actual_past_and_diverge_in_the_angels_future:
  fixes continued ended :: "'kind"
    and past future :: "'kind \<Rightarrow> bool"
  assumes "past continued \<and> past ended"
    "future continued \<and> \<not> future ended"
  shows "(\<exists> k. past k \<and> future k) \<and> (\<exists> k. past k \<and> \<not> future k) \<and> \<not> (\<forall> k. past k \<longrightarrow> future k)"
  using assms by auto

lemma being_without_a_temporal_bound_is_compatible_with_a_determinate_created_nature:
  fixes creature :: "'kind"
    and temporalBound natureBound :: "'kind \<Rightarrow> bool"
  assumes "\<not> temporalBound creature"
    "natureBound creature"
  shows "\<not> (\<forall> k. \<not> temporalBound k \<longrightarrow> \<not> natureBound k)"
  using assms by auto

lemma the_plural_ages_in_esdras_would_imply_many_measures_only_if_the_interpretation_distinguishes_the_standards:
  fixes first later :: "'kind"
    and standard :: "'kind \<Rightarrow> nat"
  assumes "first \<noteq> later"
    "\<forall> x y. standard x = standard y \<longrightarrow> x = y"
  shows "standard first \<noteq> standard later"
  using assms by auto

lemma different_kinds_of_substance_would_require_different_measures_if_measure_tracks_natural_genus:
  fixes star angel :: "'kind"
    and genus measure :: "'kind \<Rightarrow> nat"
  assumes "genus star \<noteq> genus angel"
    "\<forall> x y. measure x = measure y \<longrightarrow> genus x = genus y"
  shows "measure star \<noteq> measure angel"
  using assms(1) assms(2)[rule_format, where x=star and y=angel] by blast

lemma an_earlier_and_a_later_beginning_imply_two_measures_only_if_sameness_of_measure_fixes_the_start:
  fixes early late :: "'person"
    and begins standard :: "'person \<Rightarrow> nat"
  assumes "begins early < begins late"
    "\<forall> x y. standard x = standard y \<longrightarrow> begins x = begins y"
  shows "standard early \<noteq> standard late"
  using assms(1) assms(2)[rule_format, where x=early and y=late] by auto

lemma requiring_causal_dependence_for_every_common_standard_excludes_a_standard_shared_by_independent_angels:
  fixes one two :: "'kind"
    and causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and standard :: "'kind \<Rightarrow> nat"
  assumes "\<not> causes one two \<and> \<not> causes two one"
    "\<forall> x y. standard x = standard y \<longrightarrow> causes x y \<or> causes y x"
  shows "standard one \<noteq> standard two"
  using assms(1) assms(2)[rule_format, where x=one and y=two] by blast

lemma the_contrary_infers_unity_of_aevum_via_an_ordering_by_simplicity:
  fixes aevumCount timeCount :: "nat"
  assumes "timeCount = 1"
    "0 < aevumCount"
    "aevumCount \<le> timeCount"
  shows "aevumCount = 1"
  using assms by presburger

lemma one_abstract_count_does_not_identify_two_concrete_quantities_in_which_it_is_found:
  fixes first second :: "'kind"
    and cubits :: "'kind \<Rightarrow> nat"
  assumes "first \<noteq> second"
    "cubits first = 10 \<and> cubits second = 10"
  shows "cubits first = cubits second \<and> \<not> (\<forall> x y. cubits x = cubits y \<longrightarrow> x = y)"
  proof -
    have eq: "cubits first = cubits second" using assms by simp
    have neg: "\<not> (\<forall>x y. cubits x = cubits y \<longrightarrow> x = y)" using eq assms(1) by blast
    show ?thesis using eq neg by blast
  qed

lemma common_origin_or_common_remote_matter_gives_only_relative_unity:
  fixes first second :: "'kind"
    and source matter measure :: "'kind \<Rightarrow> nat"
  assumes "source first = source second"
    "matter first = matter second"
    "measure first \<noteq> measure second"
  shows "\<not> (\<forall> x y. source x = source y \<longrightarrow> matter x = matter y \<longrightarrow> measure x = measure y)"
  using assms by auto

lemma the_choice_between_one_aevum_and_several_depends_on_the_order_of_first_measured_beings:
  fixes first :: "'kind"
    and aeviternal :: "'kind \<Rightarrow> bool"
    and standard :: "'kind \<Rightarrow> 'kind"
    and primary :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. aeviternal k \<longrightarrow> primary (standard k)"
    "\<forall> k. primary k \<longrightarrow> k = first"
  shows "\<forall> x y. aeviternal x \<longrightarrow> aeviternal y \<longrightarrow> standard x = standard y"
  using assms by auto

lemma distinct_periods_of_particular_things_do_not_require_distinct_standards:
  fixes first later :: "'kind"
    and period standard :: "'kind \<Rightarrow> nat"
  assumes "period first \<noteq> period later"
    "standard first = standard later"
  shows "\<not> (\<forall> x y. standard x = standard y \<longrightarrow> period x = period y)"
  using assms by auto

lemma differing_natural_genera_can_share_the_mode_of_being_relevant_to_a_measure:
  fixes star angel :: "'kind"
    and genus standard :: "'kind \<Rightarrow> nat"
    and stableBeing :: "'kind \<Rightarrow> bool"
  assumes "genus star \<noteq> genus angel"
    "stableBeing star \<and> stableBeing angel"
    "\<forall> x y. stableBeing x \<longrightarrow> stableBeing y \<longrightarrow> standard x = standard y"
  shows "genus star \<noteq> genus angel \<and> standard star = standard angel"
  using assms(1,2) assms(3)[rule_format, where x=star and y=angel] by blast

lemma a_common_first_measure_does_not_make_beginning_times_equal:
  fixes first later :: "'kind"
    and starts standard :: "'kind \<Rightarrow> nat"
  assumes "starts first \<noteq> starts later"
    "standard first = standard later"
  shows "\<not> (\<forall> x y. standard x = standard y \<longrightarrow> starts x = starts y)"
  using assms by auto

lemma measurement_by_a_simpler_standard_does_not_require_it_to_cause_each_measured_thing:
  fixes first second :: "'kind"
    and measures causes :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "measures first second"
    "\<not> causes first second"
  shows "\<not> (\<forall> x y. measures x y \<longrightarrow> causes x y)"
  using assms by auto

end
