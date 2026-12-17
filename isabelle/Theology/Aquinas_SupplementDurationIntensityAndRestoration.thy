theory Aquinas_SupplementDurationIntensityAndRestoration
  imports Aquinas_SupplementTwoTimesAndModesOfAwareness
begin

lemma temporal_proportion_would_limit_the_penalty_if_the_deuteronomic_measure_were_its_duration:
  fixes actSpan penaltySpan bound :: "nat"
  assumes "actSpan \<le> bound"
    "penaltySpan \<le> actSpan"
  shows "penaltySpan \<le> bound"
  using assms by auto

lemma two_different_degrees_of_fault_cannot_be_ranked_by_a_single_unchanging_measure_of_penalty:
  fixes first second :: "nat"
  assumes "first = second"
    "first < second"
  shows "False"
  using assms by simp

lemma exclusively_corrective_justice_would_rule_out_a_penalty_that_corrects_no_recipient_or_observer:
  fixes justice correctsSubject correctsOther :: "bool"
  assumes "justice \<longrightarrow> correctsSubject \<or> correctsOther"
    "\<not> correctsSubject"
    "\<not> correctsOther"
  shows "\<not> justice"
  using assms by auto

lemma a_will_directed_only_to_the_penalty_itself_or_to_a_good_end_cannot_choose_it_when_both_are_excluded:
  fixes willed forItself useful :: "bool"
  assumes "willed \<longrightarrow> forItself \<or> useful"
    "\<not> forItself"
    "\<not> useful"
  shows "\<not> willed"
  using assms by auto

lemma the_aristotelian_rule_excludes_permanence_if_accidentality_is_held_fixed_under_the_relevant_description:
  fixes penalty :: "'kind"
    and incidental permanent :: "'kind \<Rightarrow> bool"
  assumes "incidental penalty"
    "\<forall> k. incidental k \<longrightarrow> \<not> permanent k"
  shows "\<not> permanent penalty"
  using assms by auto

lemma losing_every_received_gift_for_ingratitude_would_remove_the_subject_required_for_a_continuing_penalty:
  fixes giftOfExistence losesExistence continuing :: "bool"
  assumes "giftOfExistence"
    "giftOfExistence \<longrightarrow> losesExistence"
    "continuing \<longrightarrow> \<not> losesExistence"
  shows "\<not> continuing"
  using assms by auto

lemma matthews_predicate_reaches_endless_duration_under_the_stated_reading_of_eternal:
  fixes penalty :: "'kind"
    and calledEternal endless :: "'kind \<Rightarrow> bool"
  assumes "calledEternal penalty"
    "\<forall> k. calledEternal k \<longrightarrow> endless k"
  shows "endless penalty"
  using assms by auto

lemma finite_merit_with_unending_reward_defeats_the_rule_that_every_recompense_matches_the_duration_of_its_act:
  fixes merit :: "'kind"
    and finiteAct finiteRecompense :: "'kind \<Rightarrow> bool"
  assumes "finiteAct merit \<and> \<not> finiteRecompense merit"
  shows "\<not> (\<forall> k. finiteAct k \<longrightarrow> finiteRecompense k)"
  using assms by auto

lemma the_argument_from_infinite_dignity_to_unbounded_duration_needs_a_choice_of_dimension:
  fixes unboundedMeasure unboundedIntensity unboundedDuration :: "bool"
  assumes "unboundedMeasure"
    "unboundedMeasure \<longrightarrow> unboundedIntensity \<or> unboundedDuration"
    "\<not> unboundedIntensity"
  shows "unboundedDuration"
  using assms by auto

lemma the_duration_of_exclusion_from_a_community_depends_on_membership_conditions_distinct_from_the_gravity_of_the_act:
  fixes excluded corrected :: "'person"
    and bond finalExclusion :: "'person \<Rightarrow> bool"
    and actSpan :: "'person \<Rightarrow> nat"
  assumes "actSpan excluded = actSpan corrected"
    "\<not> bond excluded \<and> bond corrected"
    "\<forall> p. finalExclusion p \<longleftrightarrow> \<not> bond p"
  shows "actSpan excluded = actSpan corrected \<and> finalExclusion excluded \<and> \<not> finalExclusion corrected"
  using assms by auto

lemma willing_an_act_and_maintaining_its_end_under_a_condition_are_distinct_from_an_unconditional_intention_to_persist:
  fixes impunity sanction :: "'kind"
    and wouldPersist :: "'kind \<Rightarrow> bool"
  assumes "wouldPersist impunity"
    "\<not> wouldPersist sanction"
  shows "\<not> (\<forall> k. wouldPersist k) \<and> impunity \<noteq> sanction"
  using assms by auto

lemma the_last_argument_for_duration_runs_through_the_absence_of_new_grace_and_the_persistence_of_unremitted_fault:
  fixes time :: "'kind"
    and acquiresGrace remitted ends :: "'kind \<Rightarrow> bool"
  assumes "\<not> acquiresGrace time"
    "\<forall> t. remitted t \<longrightarrow> acquiresGrace t"
    "\<forall> t. ends t \<longrightarrow> remitted t"
  shows "\<not> remitted time \<and> \<not> ends time"
  using assms by auto

lemma a_brief_action_may_result_in_a_status_with_a_longer_term:
  fixes act :: "'kind"
    and faultDuration penaltyDuration :: "'kind \<Rightarrow> nat"
  assumes "faultDuration act < penaltyDuration act"
  shows "\<not> (\<forall> k. faultDuration k = penaltyDuration k)"
  proof
    assume same: "\<forall>k. faultDuration k = penaltyDuration k"
    have eq: "faultDuration act = penaltyDuration act" using same by blast
    show False using eq assms by simp
  qed

lemma lombards_equal_duration_and_unequal_severity_resolve_the_objection_from_degrees_of_fault:
  fixes first second :: "'person"
    and eternal :: "'kind"
    and duration :: "'person \<Rightarrow> 'kind"
    and severity :: "'person \<Rightarrow> nat"
  assumes "duration first = eternal"
    "duration second = eternal"
    "severity first < severity second"
  shows "duration first = duration second \<and> severity first \<noteq> severity second \<and> \<not> (\<forall> x y. duration x = duration y \<longrightarrow> severity x = severity y)"
  using equal_duration_of_punishment_does_not_fix_its_degree[where first=first and second=second and eternal=eternal and duration=duration and severity=severity, OF assms] .

lemma a_warning_can_affect_earlier_hearers_even_if_its_later_execution_does_not_correct_the_excluded_person:
  fixes now future :: "'kind"
    and correctsHearer correctsRecipient :: "'kind \<Rightarrow> bool"
  assumes "correctsHearer now"
    "\<not> correctsRecipient future"
  shows "(\<exists> t. correctsHearer t) \<and> \<not> correctsRecipient future"
  using assms by auto

lemma the_specified_objects_of_approval_and_gratitude_do_not_include_suffering_as_an_end:
  fixes justice deliverance suffering :: "'kind"
    and associated rejoiced :: "'kind \<Rightarrow> bool"
  assumes "rejoiced justice \<and> rejoiced deliverance"
    "associated suffering \<and> \<not> rejoiced suffering"
  shows "(rejoiced justice \<and> rejoiced deliverance) \<and> \<not> (\<forall> k. associated k \<longrightarrow> rejoiced k)"
  using justice_and_deliverance_can_be_objects_of_joy_at_an_event_without_its_suffering_being_an_object_of_joy[where justice=justice and deliverance=deliverance and suffering=suffering and attached=associated and rejoicedIn=rejoiced, OF assms] .

lemma a_property_conditioned_on_an_abiding_fault_can_persist_at_every_stage_without_belonging_to_the_soul_as_such:
  fixes faulty penal :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. faulty t"
    "\<forall> t. faulty t \<longrightarrow> penal t"
  shows "\<forall> t. penal t"
  using assms by auto

lemma disorder_in_an_existing_subject_does_not_imply_a_title_to_its_annihilation:
  fixes person :: "'person"
    and existsNow disordered meritsLossOfBeing :: "'person \<Rightarrow> bool"
  assumes "existsNow person \<and> disordered person \<and> \<not> meritsLossOfBeing person"
  shows "\<not> (\<forall> p. existsNow p \<longrightarrow> disordered p \<longrightarrow> meritsLossOfBeing p)"
  using assms by auto

lemma universal_mercy_entails_eventual_release_for_every_creature_only_if_mercy_always_means_complete_remission:
  fixes demon :: "'kind"
    and creature mercy released :: "'kind \<Rightarrow> bool"
  assumes "creature demon"
    "\<forall> k. creature k \<longrightarrow> mercy k"
    "\<forall> k. mercy k \<longrightarrow> released k"
  shows "released demon"
  using assms by auto

lemma pauls_all_in_romans_yields_the_demonic_instance_only_if_the_domain_includes_it:
  fixes demon :: "'kind"
    and inDomain underSin receivesMercy :: "'kind \<Rightarrow> bool"
  assumes "inDomain demon \<and> underSin demon"
    "\<forall> k. inDomain k \<longrightarrow> underSin k \<longrightarrow> receivesMercy k"
  shows "receivesMercy demon"
  using assms by auto

lemma a_natural_end_for_every_member_implies_its_actual_attainment_only_with_an_individual_distribution_rule:
  fixes rational ordered reaches :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. rational k \<longrightarrow> ordered k"
    "\<forall> k. ordered k \<longrightarrow> reaches k"
  shows "\<forall> k. rational k \<longrightarrow> reaches k"
  using assms by auto

lemma matthews_prepared_fire_applies_to_the_devil_and_his_angels_on_the_enduring_reading:
  fixes angel :: "'kind"
    and named continuing :: "'kind \<Rightarrow> bool"
  assumes "named angel"
    "\<forall> k. named k \<longrightarrow> continuing k"
  shows "continuing angel"
  using assms by auto

lemma extending_a_cycle_to_the_fallen_excludes_stably_blessed_angels_only_under_a_parity_of_final_states:
  fixes allReleased blessedFall :: "bool"
  assumes "allReleased \<longrightarrow> blessedFall"
    "\<not> blessedFall"
  shows "\<not> allReleased"
  using assms by auto

lemma the_critique_of_the_cycle_depends_on_permanent_beatitude_and_a_separate_reading_of_revelation:
  fixes angel :: "'person"
    and blessed laterFalls :: "'person \<Rightarrow> bool"
    and scripturalPermanence :: "bool"
  assumes "scripturalPermanence"
    "blessed angel"
    "\<forall> p. blessed p \<longrightarrow> \<not> laterFalls p"
  shows "scripturalPermanence \<and> \<not> (\<forall> p. blessed p \<longrightarrow> laterFalls p)"
  using a_recurrent_cycle_of_final_states_conflicts_with_stable_beatitude[where blessed=angel and finallyBlessed=blessed and losesBeatitude=laterFalls, OF assms(2,3)] assms(1) by blast

lemma a_penalty_below_desert_at_every_stage_need_not_ever_reach_zero:
  fixes penalty :: "nat \<Rightarrow> nat"
    and desert :: "nat"
  assumes "\<forall> t. 0 < penalty t"
    "\<forall> t. penalty t < desert"
  shows "(\<forall> t. penalty t < desert) \<and> \<not> (\<exists> t. penalty t = 0)"
  using the_possible_mitigation_below_desert_in_this_reply_is_distinct_from_release[where penalty=penalty and desert=desert, OF assms] .

lemma a_witness_in_each_of_two_groups_does_not_entail_that_every_member_receives_the_benefit:
  fixes one two omitted :: "'person"
    and jewish gentile receives :: "'person \<Rightarrow> bool"
  assumes "jewish one \<and> receives one"
    "gentile two \<and> receives two"
    "gentile omitted \<and> \<not> receives omitted"
  shows "(\<exists> p. jewish p \<and> receives p) \<and> (\<exists> p. gentile p \<and> receives p) \<and> \<not> (\<forall> p. gentile p \<longrightarrow> receives p)"
  using assms by auto

lemma attainment_within_each_rational_kind_is_consistent_with_failure_of_an_individual_to_attain:
  fixes human angel other :: "'kind"
    and humanKind angelKind attains :: "'kind \<Rightarrow> bool"
  assumes "humanKind human \<and> attains human"
    "angelKind angel \<and> attains angel"
    "humanKind other \<and> \<not> attains other"
  shows "(\<exists> k. humanKind k \<and> attains k) \<and> (\<exists> k. angelKind k \<and> attains k) \<and> \<not> (\<forall> k. humanKind k \<longrightarrow> attains k)"
  using assms by auto

end
