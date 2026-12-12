theory Sorrow_And_The_Divine_Good_Disputed
  imports Hatred_Its_Gravity_And_Its_Causes_Disputed Charity_And_Acedia
begin

lemma treating_aristotles_judgment_on_passions_as_unrestricted_would_exclude_blame_for_acedia:
  fixes passion blameworthy :: "'a \<Rightarrow> bool"
    and acedia :: "'a"
  assumes "passion acedia"
    "\<forall> a. passion a \<longrightarrow> \<not> blameworthy a"
  shows "\<not> blameworthy acedia"
  using assms by blast

lemma the_objection_from_cassians_noonday_observation_depends_on_reducing_the_episode_to_a_bodily_defect:
  fixes atFixedHour purelyBodily culpable :: "'e \<Rightarrow> bool"
    and episode :: "'e"
  assumes "atFixedHour episode"
    "\<forall> e. atFixedHour e \<longrightarrow> purelyBodily e"
    "\<forall> e. purelyBodily e \<longrightarrow> \<not> culpable e"
  shows "\<not> culpable episode"
  using assms by blast

lemma the_objection_from_other_monasteries_takes_discontent_with_local_goods_as_a_mark_of_humility:
  fixes admiresDistant fromHumility culpable :: "'a \<Rightarrow> bool"
    and comparison :: "'a"
  assumes "admiresDistant comparison"
    "\<forall> a. admiresDistant a \<longrightarrow> fromHumility a"
    "\<forall> a. fromHumility a \<longrightarrow> \<not> culpable a"
  shows "\<not> culpable comparison"
  using assms by blast

lemma the_objection_from_resisting_acedia_identifies_avoiding_sin_with_withdrawing_from_its_assault:
  fixes sinful requiresWithdrawal :: "'t \<Rightarrow> bool"
    and temptation :: "'t"
  assumes "\<forall> t. sinful t \<longrightarrow> requiresWithdrawal t"
    "\<not> requiresWithdrawal temptation"
  shows "\<not> sinful temptation"
  using assms by blast

lemma sirachs_command_to_bear_the_bonds_of_wisdom_locates_sorrow_at_that_good_under_a_prohibition:
  fixes forbidden sinful :: "'a \<Rightarrow> bool"
    and rejectsWisdom :: "'a"
  assumes "forbidden rejectsWisdom"
    "\<forall> a. forbidden a \<longrightarrow> sinful a"
  shows "sinful rejectsWisdom"
  using assms by blast

lemma a_fitting_object_of_sorrow_does_not_suffice_if_its_weight_disables_good_action:
  fixes appropriateObject preventsGood properlyMeasured :: "'s \<Rightarrow> bool"
    and sorrow :: "'s"
  assumes "appropriateObject sorrow"
    "preventsGood sorrow"
    "\<forall> s. properlyMeasured s \<longrightarrow> \<not> preventsGood s"
  shows "appropriateObject sorrow \<and> \<not> properlyMeasured sorrow"
  using assms by (rule sorrow_can_fail_by_its_object_or_by_disabling_good_action)

lemma the_regular_incidence_of_a_bodily_condition_can_explain_susceptibility_through_the_sensitive_appetite:
  fixes fastingInHeat bodilyBurden susceptibleToSorrow :: "'t \<Rightarrow> bool"
    and noon :: "'t"
  assumes "fastingInHeat noon"
    "\<forall> t. fastingInHeat t \<longrightarrow> bodilyBurden t"
    "\<forall> t. bodilyBurden t \<longrightarrow> susceptibleToSorrow t"
  shows "susceptibleToSorrow noon"
  using assms by blast

lemma recognizing_ones_limit_and_esteeming_anothers_gift_can_coexist_with_gratitude_for_ones_own:
  fixes recognizesLimit esteemsAnother thanksForOwn despisesOwn :: "'p \<Rightarrow> bool"
    and monk :: "'p"
  assumes "recognizesLimit monk"
    "esteemsAnother monk"
    "thanksForOwn monk"
    "\<forall> p. thanksForOwn p \<longrightarrow> \<not> despisesOwn p"
  shows "\<exists> p. recognizesLimit p \<and> esteemsAnother p \<and> \<not> despisesOwn p"
  using assms by blast

lemma the_effect_of_sustained_attention_can_call_for_different_responses_to_different_temptations:
  fixes weakens strengthens withdraw persist :: "'t \<Rightarrow> bool"
    and acedia other :: "'t"
  assumes "weakens acedia"
    "strengthens other"
    "\<forall> t. weakens t \<longrightarrow> persist t"
    "\<forall> t. strengthens t \<longrightarrow> withdraw t"
  shows "persist acedia \<and> withdraw other"
  using assms by blast

lemma a_feature_shared_by_two_distinct_vices_cannot_identify_one_of_them_by_itself:
  fixes avoidsSomeSpiritualGood :: "'v \<Rightarrow> bool"
    and lust gluttony :: "'v"
  assumes "avoidsSomeSpiritualGood lust"
    "avoidsSomeSpiritualGood gluttony"
    "lust \<noteq> gluttony"
  shows "\<not> (\<forall> v w. avoidsSomeSpiritualGood v \<longrightarrow> avoidsSomeSpiritualGood w \<longrightarrow> v = w)"
  using assms by blast

lemma the_objection_from_joy_transfers_distinct_habit_status_across_the_contrary_pair:
  fixes specialVice :: "'v \<Rightarrow> bool"
    and specialVirtue :: "'a \<Rightarrow> bool"
    and opposed :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and acedia :: "'v"
    and joy :: "'a"
  assumes "opposed acedia joy"
    "\<forall> v a. opposed v a \<longrightarrow> specialVice v \<longrightarrow> specialVirtue a"
    "\<not> specialVirtue joy"
  shows "\<not> specialVice acedia"
  using assms by blast

lemma the_objection_from_bodily_rest_requires_labor_to_exhaust_the_ways_of_specifying_spiritual_sorrow:
  fixes opposite :: "'v \<Rightarrow> 'o"
    and sloth acedia :: "'v"
    and diligence joy :: "'o"
    and specifiedOnlyByToil :: "'v \<Rightarrow> bool"
  assumes "opposite sloth = diligence"
    "opposite acedia = joy"
    "joy \<noteq> diligence"
    "\<forall> v. specifiedOnlyByToil v \<longrightarrow> v = sloth"
  shows "\<not> specifiedOnlyByToil acedia"
  using assms by metis

lemma gregorys_distinction_supports_separate_classification_given_his_enumeration_of_kinds_of_vice:
  fixes listedSeparately distinctKind :: "'v \<Rightarrow> bool"
    and acedia :: "'v"
  assumes "listedSeparately acedia"
    "\<forall> v. listedSeparately v \<longrightarrow> distinctKind v"
  shows "distinctKind acedia"
  using assms by blast

lemma the_divine_good_and_the_bodily_burden_distinguish_the_acts_invoked_in_the_joint_reply:
  fixes saddens :: "'s \<Rightarrow> 'g"
    and acedia discomfort :: "'s"
    and divineGood toil :: "'g"
  assumes "saddens acedia = divineGood"
    "saddens discomfort = toil"
    "divineGood \<noteq> toil"
  shows "acedia \<noteq> discomfort"
  using assms by (rule sorrow_at_the_divine_good_has_a_distinctive_object)

end
