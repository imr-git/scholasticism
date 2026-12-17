theory Particular_Avoidability_And_The_Movement_Of_Existing_Charity
  imports Charity_And_Growth Moral_Need_For_Grace Causes_And_Inseparable_Effects_In_Penitential_Remission
begin

lemma a_resolution_to_avoid_every_venial_fault_together_would_be_impossible_under_the_objections_reading_of_amendment:
  fixes person :: "'p"
    and trulyRepents jointlyResolves jointlyCan :: "'p \<Rightarrow> bool"
  assumes "\<not> jointlyCan person"
    "\<forall> p. trulyRepents p \<longrightarrow> jointlyResolves p"
    "\<forall> p. jointlyResolves p \<longrightarrow> jointlyCan p"
  shows "\<not> trulyRepents person"
  using assms by blast

lemma the_power_to_avoid_each_particular_fault_and_the_purpose_to_reduce_faults_can_coexist_without_a_single_course_that_avoids_all:
  fixes person :: "'p"
    and seeksProgress :: "'p \<Rightarrow> bool"
    and avoids :: "bool \<Rightarrow> bool \<Rightarrow> bool"
  assumes "\<forall> c e. avoids c e \<longleftrightarrow> c = e"
    "seeksProgress person"
  shows "seeksProgress person \<and> (\<forall> e. \<exists> c. avoids c e) \<and> \<not> (\<exists> c. \<forall> e. avoids c e)"
proof -
  have h: "(\<forall>e::bool. \<exists>c::bool. c=e) \<and> \<not> (\<exists>c::bool. \<forall>e::bool. c=e)" by (rule particular_avoidability_is_not_joint_avoidability)
  from h assms show ?thesis by blast
qed

lemma the_sleeping_witness_would_refute_an_unqualified_requirement_to_recall_every_fault_at_the_moment_of_its_remission:
  fixes witness :: "'p"
    and entersGlory hasVenial recalls :: "'p \<Rightarrow> bool"
  assumes "entersGlory witness"
    "\<not> recalls witness"
    "\<forall> p. entersGlory p \<longrightarrow> \<not> hasVenial p"
  shows "(\<not> hasVenial witness \<and> \<not> recalls witness) \<and> \<not> (\<forall> p. \<not> hasVenial p \<longrightarrow> recalls p)"
  using assms by blast

lemma the_baptismal_effect_ascribed_to_suffering_accepted_for_christ_is_qualified_by_present_attachment_to_fault:
  fixes witness :: "'p"
    and accepted currentlyAttached hasBaptismalEffect mortalCleared venialCleared :: "'p \<Rightarrow> bool"
  assumes "accepted witness"
    "\<not> currentlyAttached witness"
    "\<forall> p. accepted p \<longrightarrow> \<not> currentlyAttached p \<longrightarrow> hasBaptismalEffect p"
    "\<forall> p. hasBaptismalEffect p \<longrightarrow> mortalCleared p \<and> venialCleared p"
  shows "hasBaptismalEffect witness \<and> mortalCleared witness \<and> venialCleared witness"
  using assms by blast

lemma fervor_can_exclude_an_impediment_without_explicit_displeasure_at_a_particular_fault:
  fixes person :: "'p"
    and fervent impeded explicitlyRegrets :: "'p \<Rightarrow> bool"
  assumes "fervent person"
    "\<not> explicitlyRegrets person"
    "\<forall> p. fervent p \<longrightarrow> \<not> impeded p"
  shows "(fervent person \<and> \<not> impeded person) \<and> \<not> explicitlyRegrets person"
  using assms by blast

lemma a_fervent_turn_to_god_can_include_the_rejection_of_an_obstacle_that_is_not_explicitly_recalled:
  fixes person :: "'p"
    and fault :: "'f"
    and explicitlyRecalls implicitlyRejects :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and ferventCharity :: "'p \<Rightarrow> bool"
  assumes "ferventCharity person"
    "\<forall> f. ferventCharity person \<longrightarrow> implicitlyRejects person f"
    "\<not> explicitlyRecalls person fault"
  shows "implicitlyRejects person fault \<and> \<not> explicitlyRecalls person fault"
  by (rule rejection_included_in_a_general_movement_of_charity_need_not_be_explicit_recollection[where person=person and fault=fault and explicitlyRecalls=explicitlyRecalls and implicitlyRejects=implicitlyRejects and ferventCharity=ferventCharity, OF assms(1-3)])

lemma the_daily_penitential_practice_is_evidence_against_an_account_making_any_penitential_movement_superfluous:
  fixes practice :: "'r"
    and meaningful superfluous :: "'r \<Rightarrow> bool"
    and noPenitentialRole :: "bool"
  assumes "meaningful practice"
    "noPenitentialRole \<longrightarrow> superfluous practice"
    "\<forall> r. meaningful r \<longrightarrow> \<not> superfluous r"
  shows "\<not> noPenitentialRole"
  using assms by blast

lemma an_existing_habit_of_charity_with_a_venial_attachment_is_a_counterexample_to_treating_habitual_displeasure_as_sufficient:
  fixes person :: "'p"
    and charity habituallyRejects attached remitted :: "'p \<Rightarrow> bool"
  assumes "charity person \<and> attached person"
    "\<forall> p. charity p \<longrightarrow> habituallyRejects p"
    "\<forall> p. attached p \<longrightarrow> \<not> remitted p"
  shows "(habituallyRejects person \<and> \<not> remitted person) \<and> \<not> (\<forall> p. habituallyRejects p \<longrightarrow> remitted p)"
  using assms by blast

lemma the_dependence_of_remission_on_grace_implies_an_infusion_only_if_grace_cannot_act_through_a_gift_already_present:
  fixes forgiven byGrace newInfusion :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "forgiven person"
    "\<forall> p. forgiven p \<longrightarrow> byGrace p"
    "\<forall> p. byGrace p \<longrightarrow> newInfusion p"
  shows "newInfusion person"
  using assms by blast

lemma a_new_act_of_an_existing_grace_can_be_the_cause_of_pardon_without_a_new_habitual_gift:
  fixes person :: "'p"
    and existing acts dislodges remitted newGift :: "'p \<Rightarrow> bool"
  assumes "existing person \<and> acts person \<and> \<not> newGift person"
    "\<forall> p. existing p \<longrightarrow> acts p \<longrightarrow> dislodges p"
    "\<forall> p. dislodges p \<longrightarrow> remitted p"
  shows "(remitted person \<and> \<not> newGift person) \<and> \<not> (\<forall> p. remitted p \<longrightarrow> newGift p)"
  using assms by blast

lemma substituting_sacramental_penance_for_any_penitential_movement_would_make_new_infusion_necessary:
  fixes person :: "'p"
    and pardoned repents sacrament newGift :: "'p \<Rightarrow> bool"
  assumes "pardoned person"
    "\<forall> p. pardoned p \<longrightarrow> repents p"
    "\<forall> p. repents p \<longrightarrow> sacrament p"
    "\<forall> p. sacrament p \<longrightarrow> newGift p"
  shows "newGift person"
  using assms by blast

lemma an_interior_act_of_the_virtue_can_meet_the_condition_of_venial_remission_without_the_priests_formal_absolution:
  fixes person :: "'p"
    and pardoned acts absolved sacrament :: "'p \<Rightarrow> bool"
  assumes "pardoned person \<and> \<not> absolved person"
    "\<forall> p. pardoned p \<longrightarrow> acts p"
    "\<forall> p. sacrament p \<longrightarrow> absolved p"
  shows "acts person \<and> \<not> sacrament person \<and> \<not> (\<forall> p. pardoned p \<longrightarrow> sacrament p)"
  using assms by blast

lemma a_stain_requires_a_new_source_of_beauty_if_every_stain_is_the_privation_of_that_source:
  fixes person :: "'p"
    and stain removed lostBeauty needsNewGift :: "'p \<Rightarrow> bool"
  assumes "stain person \<and> removed person"
    "\<forall> p. stain p \<longrightarrow> lostBeauty p"
    "\<forall> p. lostBeauty p \<longrightarrow> removed p \<longrightarrow> needsNewGift p"
  shows "needsNewGift person"
  using assms by blast

lemma a_layer_of_dust_can_obscure_an_existing_beauty_while_a_missing_due_proportion_is_a_privation:
  fixes dusty deprived :: "'p"
    and dueBeauty impeded seemsStained :: "'p \<Rightarrow> bool"
  assumes "dueBeauty dusty \<and> impeded dusty"
    "\<not> dueBeauty deprived"
    "\<forall> p. impeded p \<longrightarrow> seemsStained p"
    "\<forall> p. \<not> dueBeauty p \<longrightarrow> seemsStained p"
  shows "(seemsStained dusty \<and> dueBeauty dusty) \<and> (seemsStained deprived \<and> \<not> dueBeauty deprived) \<and> dusty \<noteq> deprived"
  using assms by blast

lemma a_venial_fault_can_dispose_toward_losing_charity_without_having_removed_the_habit_that_would_need_reinfusion:
  fixes venial :: "'a"
    and disposesToLoss withdrawsFromEnd :: "'a \<Rightarrow> bool"
  assumes "disposesToLoss venial"
    "\<not> withdrawsFromEnd venial"
  shows "(disposesToLoss venial \<and> \<not> withdrawsFromEnd venial) \<and> \<not> (\<forall> a. disposesToLoss a \<longrightarrow> withdrawsFromEnd a)"
proof -
  have h: "\<not> (\<forall>a. disposesToLoss a \<longrightarrow> withdrawsFromEnd a)" by (rule being_disposed_to_lose_a_habit_does_not_establish_a_present_decrease[where venial=venial and disposesToLoss=disposesToLoss and withdrawsFromEnd=withdrawsFromEnd, OF assms(1,2)])
  from h assms show ?thesis by blast
qed

lemma a_fresh_infusion_with_its_free_movement_can_remove_a_venial_impediment_although_an_act_of_existing_charity_already_suffices:
  fixes person :: "'p"
    and acts pardoned newGift :: "'p \<Rightarrow> bool"
  assumes "acts person \<and> \<not> newGift person"
    "\<forall> p. acts p \<longrightarrow> pardoned p"
    "\<forall> p. newGift p \<longrightarrow> acts p"
  shows "(\<forall> p. newGift p \<longrightarrow> pardoned p) \<and> \<not> (\<forall> p. pardoned p \<longrightarrow> newGift p)"
  using assms by blast

end
