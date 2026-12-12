theory First_Sanctification_And_The_Exercise_Of_Choice
  imports Moral_Counsel The_Subject_Of_Conception_And_The_Mode_Of_Its_Causation
begin

lemma a_universal_delay_of_spiritual_life_would_leave_an_earlier_living_stage_without_sanctifying_grace:
  fixes living spiritual :: "'t \<Rightarrow> bool"
    and initial :: "'t"
  assumes "living initial"
    "\<forall> t. living t \<longrightarrow> (\<exists> earlier. living earlier \<and> \<not> spiritual earlier)"
  shows "\<exists> t. living t \<and> \<not> spiritual t"
  using assms by blast

lemma perfect_spirituality_from_the_beginning_excludes_membership_in_the_class_that_progresses_from_an_earlier_unperfected_stage:
  fixes human full :: "'t \<Rightarrow> bool"
    and gainsByProgress :: "bool"
  assumes "\<forall> t. human t \<longrightarrow> full t"
    "gainsByProgress \<longrightarrow> (\<exists> t. human t \<and> \<not> full t)"
  shows "\<not> gainsByProgress"
  using assms by blast

lemma identifying_all_sanctification_with_cleansing_from_personal_sin_would_exclude_the_sinless:
  fixes christ :: "'p"
    and sanctified previouslySinned :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. sanctified p \<longrightarrow> previouslySinned p"
    "\<not> previouslySinned christ"
  shows "\<not> sanctified christ"
  using assms by blast

lemma a_subject_can_begin_to_be_human_and_holy_without_an_earlier_human_subject_deprived_of_holiness:
  fixes human holyAsHuman :: "'t \<Rightarrow> bool"
    and earlier first :: "'t"
  assumes "\<not> human earlier"
    "\<forall> t. holyAsHuman t \<longrightarrow> human t"
    "human first"
    "\<forall> t. human t \<longrightarrow> holyAsHuman t"
  shows "(\<not> holyAsHuman earlier \<and> holyAsHuman first) \<and> \<not> (\<exists> t. human t \<and> \<not> holyAsHuman t)"
  using assms by blast

lemma the_analogy_with_the_uncreated_word_requires_transferring_an_exemption_from_receiving_to_the_cause_of_sanctification:
  fixes creation sanctification :: "'k"
    and mediates receives :: "'k \<Rightarrow> bool"
  assumes "mediates creation \<and> \<not> receives creation"
    "mediates sanctification"
    "\<forall> k. mediates k \<longrightarrow> \<not> receives k"
  shows "\<not> receives creation \<and> \<not> receives sanctification"
  using assms by blast

lemma instrumental_sanctification_allows_the_same_humanity_to_receive_and_communicate_holiness:
  fixes humanity disciple :: "'p"
    and empowered holy :: "'p \<Rightarrow> bool"
    and actsOn :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "empowered humanity"
    "\<forall> p. empowered p \<longrightarrow> holy p"
    "actsOn humanity disciple"
  shows "(holy humanity \<and> actsOn humanity disciple) \<and> \<not> (\<forall> a b. actsOn a b \<longrightarrow> \<not> holy a)"
  using assms by blast

lemma luke_and_john_supply_a_case_of_one_born_holy_and_sent_by_the_father_who_sanctifies_him:
  fixes child sentOne :: "'p"
    and bornHoly sanctified sent :: "'p \<Rightarrow> bool"
  assumes "bornHoly child"
    "sanctified sentOne \<and> sent sentOne"
    "child = sentOne"
  shows "\<exists> p. bornHoly p \<and> sanctified p \<and> sent p"
  using assms by auto

lemma the_first_subject_of_animation_and_personal_assumption_is_already_the_recipient_of_grace_from_the_union:
  fixes first :: "'t"
    and flesh animated assumed fullGrace :: "'t \<Rightarrow> bool"
  assumes "flesh first"
    "\<forall> t. flesh t \<longrightarrow> animated t"
    "\<forall> t. flesh t \<longrightarrow> assumed t"
    "\<forall> t. assumed t \<longrightarrow> fullGrace t"
  shows "(animated first \<and> assumed first) \<and> fullGrace first"
proof -
  have state: "(flesh first \<and> animated first \<and> assumed first) \<and> \<not>(\<exists>t. flesh t \<and> animated t \<and> \<not> assumed t)" by (rule damascenes_three_simultaneous_descriptions_exclude_a_stage_of_animated_flesh_not_yet_belonging_to_the_word[OF assms(1-3)])
  from state have united: "assumed first" by blast
  have holy: "fullGrace first" by (rule personal_union_at_conception_places_the_fullness_of_grace_there[OF united assms(4)])
  from state holy show ?thesis by blast
qed

lemma interpreting_priority_of_being_over_operation_as_an_earlier_time_would_exclude_operation_at_a_first_instant:
  fixes first :: "'t"
    and before :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and existsAt acts :: "'t \<Rightarrow> bool"
  assumes "\<not> (\<exists> t. before t first \<and> existsAt t)"
    "\<forall> t. acts t \<longrightarrow> (\<exists> s. before s t \<and> existsAt s)"
  shows "\<not> acts first"
  using assms by blast

lemma simultaneous_operation_preserves_dependence_on_being_without_a_strictly_earlier_existing_agent:
  fixes first :: "'t"
    and perfect blocked acts :: "'t \<Rightarrow> bool"
    and earlier :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "perfect first"
    "\<not> blocked first"
    "\<forall> t. perfect t \<longrightarrow> \<not> blocked t \<longrightarrow> acts t"
    "\<not> (\<exists> t. earlier t first \<and> perfect t)"
  shows "acts first \<and> \<not> (\<forall> t. acts t \<longrightarrow> (\<exists> s. earlier s t \<and> perfect s))"
  using assms by blast

lemma if_every_choice_needs_a_completed_earlier_deliberation_a_first_instant_cannot_contain_choice:
  fixes first :: "'t"
    and previous :: "'t \<Rightarrow> 't \<Rightarrow> bool"
    and chooses inquires :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. chooses t \<longrightarrow> (\<exists> s. previous s t \<and> inquires s)"
    "\<not> (\<exists> s. previous s first \<and> inquires s)"
  shows "\<not> chooses first"
  using assms by blast

lemma the_inquiry_due_for_a_doubtful_choice_does_not_impose_deliberative_delay_on_an_already_certain_choice:
  fixes doubtful clear :: "'g"
    and chosen judged uncertain inquiry needsPriorSearch :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. chosen g \<longrightarrow> judged g"
    "\<forall> g. judged g \<longrightarrow> uncertain g \<longrightarrow> inquiry g"
    "uncertain doubtful"
    "chosen doubtful"
    "\<not> uncertain clear"
    "\<forall> g. needsPriorSearch g \<longrightarrow> uncertain g"
  shows "inquiry doubtful \<and> \<not> needsPriorSearch clear"
proof -
  have search: "inquiry doubtful" by (rule uncertainty_calls_for_inquiry[OF assms(1-4)])
  from search assms(5,6) show ?thesis by blast
qed

lemma a_chain_from_choice_to_sensation_and_suitable_organs_would_block_choice_if_suitable_organs_were_absent:
  fixes first :: "'t"
    and choice understands senses organs :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. choice t \<longrightarrow> understands t"
    "\<forall> t. understands t \<longrightarrow> senses t"
    "\<forall> t. senses t \<longrightarrow> organs t"
    "\<not> organs first"
  shows "\<not> choice first"
  using assms by blast

lemma an_intellectual_act_from_an_infused_form_can_remain_available_under_the_assumption_that_sensation_is_absent:
  fixes first :: "'t"
    and infused intellect sensation :: "'t \<Rightarrow> bool"
  assumes "infused first"
    "\<forall> t. infused t \<longrightarrow> intellect t"
  shows "intellect first \<and> (\<not> sensation first \<longrightarrow> \<not> (\<forall> t. intellect t \<longrightarrow> sensation t))"
  using assms by blast

lemma perfect_humanity_at_the_coming_of_the_word_supplies_the_human_capacity_for_free_judgment_there:
  fixes first :: "'t"
    and came perfect usesChoice :: "'t \<Rightarrow> bool"
  assumes "came first"
    "\<forall> t. came t \<longrightarrow> perfect t"
    "\<forall> t. perfect t \<longrightarrow> usesChoice t"
  shows "perfect first \<and> usesChoice first"
  using assms by blast

end
