theory The_Grounds_Of_Liability_And_The_Remnants_Of_Habit
  imports From_The_Common_Cause_To_The_Individual_Recipient Moral_Habit_Causes Moral_Grace_Divisions Moral_Penal_Debt Undivided_Pardon_And_Partial_Amendment
begin

lemma the_removal_of_guilt_entails_the_removal_of_every_liability_if_guilt_is_the_necessary_present_cause_of_each:
  fixes person :: "'p"
    and guilty :: "'p \<Rightarrow> bool"
    and due :: "'p \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "\<not> guilty person"
    "\<forall> p d. due p d \<longrightarrow> guilty p"
  shows "\<forall> d. \<not> due person d"
  using assms by blast

lemma removing_the_formal_aversion_abolishes_the_species_of_mortal_fault_while_a_material_disorder_can_leave_a_temporal_debt:
  fixes person :: "'p"
    and averted mortalFault disordered temporalDebt :: "'p \<Rightarrow> bool"
  assumes "\<not> averted person"
    "\<forall> p. mortalFault p \<longrightarrow> averted p"
    "disordered person"
    "\<forall> p. disordered p \<longrightarrow> temporalDebt p"
  shows "(\<not> mortalFault person \<and> temporalDebt person) \<and> \<not> (\<forall> p. temporalDebt p \<longrightarrow> mortalFault p)"
  using assms by blast

lemma the_simultaneity_of_fault_and_debt_at_the_fall_carries_over_to_pardon_only_under_a_premise_about_the_timing_of_the_gift:
  fixes fall incursGuilt incursDebt remitsGuilt remitsDebt :: "'t"
  assumes "incursGuilt = fall \<and> incursDebt = fall"
    "incursGuilt = incursDebt \<longrightarrow> remitsGuilt = remitsDebt"
  shows "remitsGuilt = remitsDebt"
  using assms by blast

lemma one_grace_can_restore_the_person_and_support_the_subsequent_free_work_by_which_a_temporal_penalty_is_discharged:
  fixes grace :: "'g"
    and firstAct laterAct :: "'t"
    and heals supportsFreeWork operative cooperative :: "'g \<Rightarrow> bool"
    and clearsGuilt clearsTemporal :: "'g \<Rightarrow> 't \<Rightarrow> bool"
  assumes "heals grace \<and> supportsFreeWork grace"
    "\<forall> g. heals g \<longrightarrow> operative g"
    "\<forall> g. supportsFreeWork g \<longrightarrow> cooperative g"
    "\<forall> g. operative g \<longrightarrow> clearsGuilt g firstAct"
    "\<forall> g. cooperative g \<longrightarrow> clearsTemporal g laterAct"
  shows "(operative grace \<and> cooperative grace) \<and> clearsGuilt grace firstAct \<and> clearsTemporal grace laterAct"
proof -
  have h: "operative grace \<and> cooperative grace" by (rule one_habitual_gift_can_operate_and_cooperate_under_different_effects[where grace=grace and heals=heals and supportsFreeWork=supportsFreeWork and operative=operative and cooperative=cooperative, OF assms(1-3)])
  from h assms(4,5) show ?thesis by blast
qed

lemma sufficient_satisfaction_for_every_penalty_would_entail_immediate_discharge_only_if_every_recipient_participated_fully_at_first:
  fixes sufficient dischargedAtFirst :: "'d \<Rightarrow> bool"
  assumes "\<forall> d. sufficient d"
    "\<forall> d. sufficient d \<longrightarrow> dischargedAtFirst d"
  shows "\<forall> d. dischargedAtFirst d"
  using assms by blast

lemma the_same_passion_can_be_fully_applied_in_baptism_and_applied_according_to_the_penitents_acts_after_a_later_fault:
  fixes initial later :: "'t"
    and baptism penance allDischarged guiltRemoved :: "'t \<Rightarrow> bool"
  assumes "baptism initial"
    "initial \<noteq> later"
    "\<forall> a b. baptism a \<longrightarrow> baptism b \<longrightarrow> a = b"
    "penance later"
    "\<forall> t. baptism t \<longrightarrow> allDischarged t"
    "\<forall> t. penance t \<longrightarrow> guiltRemoved t"
    "\<not> allDischarged later"
  shows "allDischarged initial \<and> (\<not> baptism later \<and> guiltRemoved later \<and> \<not> allDischarged later)"
proof -
  have h: "(baptism initial \<and> \<not> baptism later) \<and> penance later" by (rule a_single_baptism_and_a_subsequent_fault_distinguish_two_ways_of_participating_in_satisfaction[where initial=initial and later=later and baptism=baptism and penance=penance, OF assms(1-4)])
  from h assms(5-7) show ?thesis by blast
qed

lemma nathans_two_announcements_put_the_pardon_of_david_and_a_remaining_temporal_consequence_in_the_same_case:
  fixes david child :: "'p"
    and pardon dies :: "'p \<Rightarrow> bool"
    and consequenceFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "pardon david \<and> \<not> dies david"
    "dies child"
    "dies child \<longrightarrow> consequenceFor child david"
  shows "(pardon david \<and> consequenceFor child david) \<and> david \<noteq> child"
  using assms by blast

lemma ending_aversion_cancels_eternal_liability_without_equating_it_to_the_debt_from_a_remaining_finite_disorder:
  fixes person :: "'p"
    and reconciled guilt restitutionDue satisfies eternal :: "'p \<Rightarrow> bool"
  assumes "reconciled person"
    "\<forall> p. reconciled p \<longrightarrow> \<not> guilt p"
    "restitutionDue person"
    "\<forall> p. restitutionDue p \<longrightarrow> satisfies p"
    "\<forall> p. eternal p \<longrightarrow> guilt p"
  shows "\<not> eternal person \<and> satisfies person \<and> \<not> guilt person"
proof -
  have h: "\<not> guilt person \<and> satisfies person" by (rule forgiveness_can_leave_a_debt_of_satisfaction[where a=person and reconciled=reconciled and guilt=guilt and restitutionDue=restitutionDue and satisfaction=satisfies, OF assms(1-4)])
  from h assms(5) show ?thesis by blast
qed

lemma the_sabbath_healing_of_the_whole_person_would_exclude_every_lingering_disposition_if_wholeness_were_necessarily_immediate:
  fixes patient :: "'p"
    and healedWhole clearAtFirst traceAtFirst :: "'p \<Rightarrow> bool"
  assumes "healedWhole patient"
    "\<forall> p. healedWhole p \<longrightarrow> clearAtFirst p"
    "\<forall> p. clearAtFirst p \<longrightarrow> \<not> traceAtFirst p"
  shows "\<not> traceAtFirst patient"
  using assms by blast

lemma the_immediate_recovery_of_peters_mother_in_law_and_the_gradual_recovery_of_the_blind_man_distinguish_completeness_from_speed:
  fixes woman blind :: "'p"
    and complete earlyClear :: "'p \<Rightarrow> bool"
  assumes "complete woman \<and> earlyClear woman"
    "complete blind \<and> \<not> earlyClear blind"
  shows "(\<exists> p. complete p \<and> earlyClear p) \<and> (\<exists> p. complete p \<and> \<not> earlyClear p) \<and> \<not> (\<forall> p. complete p \<longrightarrow> earlyClear p)"
  using assms by blast

lemma the_superiority_of_good_reaches_the_time_of_every_effect_only_if_the_harm_itself_was_fully_incurred_in_one_act:
  fixes initialAct :: "'a"
    and infectsFully curesFully :: "'a \<Rightarrow> bool"
  assumes "infectsFully initialAct"
    "\<forall> a. infectsFully a \<longrightarrow> curesFully a"
  shows "curesFully initialAct"
  using assms by blast

lemma one_act_and_many_repetitions_can_induce_different_strengths_of_a_disposition:
  fixes practiced novice :: "'p"
    and moved repeated disposed stableHabit :: "'p \<Rightarrow> bool"
  assumes "moved practiced"
    "repeated practiced"
    "\<forall> p. moved p \<longrightarrow> repeated p \<longrightarrow> disposed p"
    "\<forall> p. disposed p \<longrightarrow> repeated p \<longrightarrow> stableHabit p"
    "disposed novice \<and> \<not> stableHabit novice"
  shows "(stableHabit practiced \<and> disposed novice \<and> \<not> stableHabit novice) \<and> practiced \<noteq> novice"
proof -
  have h: "stableHabit practiced" by (rule repeated_acts_dispose_the_recipient[where appetite=practiced and moved=moved and repeated=repeated and disposed=disposed and stableHabit=stableHabit, OF assms(1-4)])
  from h assms(5) show ?thesis by blast
qed

lemma a_transfer_from_human_practice_to_divine_remission_requires_that_the_effect_of_a_course_of_practice_be_present_at_its_beginning:
  fixes beginning completion :: "'t"
    and freeOfTraces :: "'t \<Rightarrow> bool"
  assumes "freeOfTraces completion"
    "freeOfTraces completion \<longrightarrow> freeOfTraces beginning"
  shows "freeOfTraces beginning"
  using assms by blast

lemma progress_from_one_good_exercise_can_fall_short_of_the_acquired_virtue_to_which_later_exercise_contributes:
  fixes firstAct :: "'a"
    and single settlesAll acquired improves :: "'a \<Rightarrow> bool"
  assumes "single firstAct"
    "\<forall> x. single x \<longrightarrow> \<not> settlesAll x"
    "\<forall> x. acquired x \<longrightarrow> settlesAll x"
    "improves firstAct"
  shows "(improves firstAct \<and> \<not> acquired firstAct) \<and> \<not> (\<forall> a. improves a \<longrightarrow> acquired a)"
proof -
  have n: "\<not> acquired firstAct" by (rule one_act_does_not_form_moral_virtue[where a=firstAct and singleParticular=single and settlesAll=settlesAll and moralHabit=acquired, OF assms(1-3)])
  from n assms(4) show ?thesis by blast
qed

lemma the_two_stages_of_sight_in_mark_eight_supply_a_figure_of_restored_spiritual_vision_before_complete_recovery:
  fixes firstSight fullSight :: "'t"
    and sees seesClearly :: "'t \<Rightarrow> bool"
  assumes "sees firstSight \<and> \<not> seesClearly firstSight"
    "seesClearly fullSight"
  shows "(sees firstSight \<and> \<not> seesClearly firstSight) \<and> firstSight \<noteq> fullSight"
  using assms by blast

lemma a_disposition_from_previous_acts_can_remain_after_pardon_without_governing_the_newly_reconciled_person:
  fixes person :: "'p"
    and reunited turnedAway formedTrace weakened dominates :: "'p \<Rightarrow> bool"
  assumes "reunited person"
    "\<forall> p. reunited p \<longrightarrow> \<not> turnedAway p"
    "formedTrace person"
    "\<forall> p. reunited p \<longrightarrow> formedTrace p \<longrightarrow> weakened p"
    "\<forall> p. weakened p \<longrightarrow> \<not> dominates p"
  shows "\<not> turnedAway person \<and> formedTrace person \<and> weakened person \<and> \<not> dominates person"
  using assms by blast

end
