theory Duration_Of_The_Act_And_The_Principle_Of_Repair
  imports When_A_Fault_Is_Also_Called_A_Penalty
begin

lemma measure_for_measure_yields_equal_duration_only_after_duration_is_selected_as_the_dimension_of_comparison:
  fixes act penalty :: "'x"
    and duration :: "'x \<Rightarrow> 'd"
    and finite :: "'d \<Rightarrow> bool"
  assumes "finite (duration act)"
    "duration penalty = duration act"
  shows "finite (duration penalty)"
  using assms by metis

lemma a_brief_deed_and_a_lasting_exclusion_can_be_proportionate_in_gravity_without_being_equal_in_time:
  fixes deed exclusion :: "'x"
    and duration :: "'x \<Rightarrow> 'd"
    and brief :: "'d \<Rightarrow> bool"
    and fits :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
  assumes "brief (duration deed)"
    "\<not> brief (duration exclusion)"
    "fits exclusion deed"
  shows "(fits exclusion deed \<and> duration exclusion \<noteq> duration deed) \<and> \<not> (\<forall> x y. fits x y \<longrightarrow> duration x = duration y)"
  using assms by metis

lemma a_course_of_medicine_ends_at_its_goal_if_its_continuation_is_wholly_governed_by_the_patients_recovery:
  fixes patient :: "'p"
    and recovered continues reachesEnd :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and time :: "'t"
  assumes "recovered patient time"
    "\<forall> p t. recovered p t \<longrightarrow> reachesEnd p t"
    "\<forall> p t. reachesEnd p t \<longrightarrow> \<not> continues p t"
  shows "\<not> continues patient time"
  using assms by blast

lemma the_medicinal_effect_of_a_public_judgment_can_belong_to_a_witness_who_is_distinct_from_the_recipient:
  fixes witness recipient :: "'p"
    and observes learns improved :: "'p \<Rightarrow> bool"
  assumes "observes witness"
    "\<forall> p. observes p \<longrightarrow> learns p"
    "\<forall> p. learns p \<longrightarrow> improved p"
    "\<not> improved recipient"
  shows "(improved witness \<and> \<not> improved recipient) \<and> witness \<noteq> recipient"
  using assms by metis

lemma wisdoms_exclusion_of_delight_in_perdition_excludes_enduring_judgment_only_if_it_is_willed_for_the_suffering_itself:
  fixes perpetual delightsInRuin :: "bool"
  assumes "\<not> delightsInRuin"
    "perpetual \<longrightarrow> delightsInRuin"
  shows "\<not> perpetual"
  using assms by blast

lemma willing_the_order_of_a_just_judgment_does_not_transfer_the_object_of_delight_to_the_suffering_it_orders:
  fixes order loss :: "'g"
    and delights :: "'g \<Rightarrow> bool"
    and callsFor :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "delights order"
    "callsFor order loss"
    "\<not> delights loss"
  shows "(order \<noteq> loss \<and> callsFor order loss) \<and> \<not> (\<forall> x y. delights x \<longrightarrow> callsFor x y \<longrightarrow> delights y)"
  using assms by metis

lemma inferring_finite_duration_from_incidentality_requires_a_rule_about_the_same_relation_in_which_the_penalty_is_incidental:
  fixes pain :: "'e"
    and foreignToNature finiteDuration :: "'e \<Rightarrow> bool"
  assumes "foreignToNature pain"
    "\<forall> e. foreignToNature e \<longrightarrow> finiteDuration e"
  shows "finiteDuration pain"
  using assms by blast

lemma what_is_incidental_to_a_natures_ordinary_good_can_follow_from_a_persisting_disorder_during_every_time_it_persists:
  fixes disordered liable :: "'t \<Rightarrow> bool"
    and unwantedByNature :: "bool"
  assumes "unwantedByNature"
    "\<forall> t. disordered t"
    "\<forall> t. disordered t \<longrightarrow> liable t"
  shows "unwantedByNature \<and> (\<forall> t. liable t)"
  using assms by blast

lemma the_judgment_in_matthew_and_the_warning_of_nonremission_in_mark_support_an_existential_counterexample_to_universal_remission:
  fixes judged blasphemer :: "'p"
    and enduring punished remitted :: "'p \<Rightarrow> bool"
  assumes "punished judged \<and> enduring judged"
    "\<not> remitted blasphemer"
  shows "((\<exists> p. punished p \<and> enduring p) \<and> \<not> (\<forall> p. remitted p)) \<and> \<not> (\<forall> p. punished p \<longrightarrow> \<not> enduring p)"
  using assms by blast

lemma the_loss_of_the_principle_of_internal_repair_can_leave_an_enduring_debt_even_where_repair_by_divine_power_remains_possible:
  fixes fault :: "'a"
    and aversion losesCharity internal enduring divineRepairPossible :: "'a \<Rightarrow> bool"
  assumes "aversion fault"
    "\<forall> a. aversion a \<longrightarrow> losesCharity a"
    "\<forall> a. losesCharity a \<longrightarrow> \<not> internal a"
    "\<forall> a. aversion a \<longrightarrow> \<not> internal a \<longrightarrow> enduring a"
    "divineRepairPossible fault"
  shows "(enduring fault \<and> \<not> internal fault \<and> divineRepairPossible fault) \<and> \<not> (\<forall> a. enduring a \<longrightarrow> \<not> divineRepairPossible a)"
proof -
 note d = aversion_from_the_last_end_removes_the_internal_principle_of_repair[where aversion=aversion and losesCharity=losesCharity and internallyReparable=internal and enduringDebt=enduring and a=fault, OF assms(1-4)]
 from d assms(1-3,5) show ?thesis by blast
qed

end
