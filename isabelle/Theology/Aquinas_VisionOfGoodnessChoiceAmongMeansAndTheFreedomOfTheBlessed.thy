theory Aquinas_VisionOfGoodnessChoiceAmongMeansAndTheFreedomOfTheBlessed
  imports Aquinas_TheNaturalActWithinTheActOfBeatitude
begin

lemma preserving_a_created_nature_yields_the_present_possibility_of_sin_only_if_creation_entails_fallibility_under_every_added_perfection:
  fixes angel :: "'person"
    and glorious created fallible canSin :: "'person \<Rightarrow> bool"
  assumes "glorious angel"
    "\<forall> x. glorious x \<longrightarrow> created x"
    "\<forall> x. created x \<longrightarrow> fallible x"
    "\<forall> x. fallible x \<longrightarrow> canSin x"
  shows "created angel \<and> canSin angel"
  using assms by blast

lemma the_power_of_one_art_to_produce_contrary_effects_does_not_by_itself_settle_the_moral_alternatives_of_another_rational_power:
  fixes medicine will :: "'person"
    and health disease wrongdoing :: "'kind"
    and rational :: "'person \<Rightarrow> bool"
    and canProduce :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "rational medicine \<and> rational will"
    "canProduce medicine health \<and> canProduce medicine disease"
    "health \<noteq> disease"
    "\<not> canProduce will wrongdoing"
  shows "(\<exists> x y. x \<noteq> y \<and> canProduce medicine x \<and> canProduce medicine y) \<and> \<not> (\<forall> p. rational p \<longrightarrow> canProduce p wrongdoing)"
  using assms by blast

lemma the_proposed_definition_of_free_choice_would_exclude_both_the_confirmed_and_the_hardened_cases_which_lombard_calls_free_in_distinct_respects:
  fixes confirmed hardened :: "'person"
    and free mayGood mayEvil :: "'person \<Rightarrow> bool"
  assumes "free confirmed \<and> free hardened"
    "\<not> mayEvil confirmed"
    "\<not> mayGood hardened"
  shows "(free confirmed \<and> \<not> mayEvil confirmed) \<and> \<not> (\<forall> a. free a \<longrightarrow> mayGood a \<and> mayEvil a)"
  proof -
    have c: "free confirmed" and h: "free hardened" using assms(1) by blast+
    have restriction: "\<not> (\<forall>a. free a \<longrightarrow> mayEvil a)" using the_opposed_angelic_cases_refute_a_uniform_two_way_test_for_free_choice[where confirmed=confirmed and hardened=hardened and free=free and mayTurnGood=mayGood and mayTurnEvil=mayEvil, OF c h assms(2,3)] by blast
    have excluded: "\<not> (\<forall>a. free a \<longrightarrow> mayGood a \<and> mayEvil a)" using restriction by blast
    show ?thesis using excluded c assms(2) by blast
  qed

lemma the_absence_of_any_will_to_sin_at_the_actual_stage_and_the_inability_to_sin_over_all_admissible_choices_have_different_logical_scopes:
  fixes present :: "'kind"
    and available wantsIllicit :: "'kind \<Rightarrow> bool"
  assumes "available present \<and> \<not> wantsIllicit present"
    "\<forall> k. available k \<longrightarrow> (wantsIllicit k \<longleftrightarrow> wantsIllicit present)"
  shows "(available present \<and> \<not> wantsIllicit present) \<and> \<not> (\<exists> k. available k \<and> wantsIllicit k)"
  using assms by blast

lemma an_unrealized_illicit_choice_can_remain_available_if_the_premise_about_the_stability_of_the_will_is_removed:
  fixes present alternative :: "'kind"
    and available wantsIllicit :: "'kind \<Rightarrow> bool"
  assumes "available present \<and> \<not> wantsIllicit present"
    "available alternative \<and> wantsIllicit alternative"
  shows "present \<noteq> alternative \<and> (\<exists> k. available k \<and> wantsIllicit k) \<and> \<not> (\<forall> k. available k \<longrightarrow> \<not> wantsIllicit k)"
  using assms by metis

lemma the_will_of_the_angel_seeing_the_divine_good_cannot_select_an_act_that_departs_from_that_good_as_its_last_end:
  fixes angel :: "'person"
    and blessed :: "'person \<Rightarrow> bool"
    and chooses aimsAtGood attends sins :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "blessed angel"
    "\<forall> a p. chooses a p \<longrightarrow> aimsAtGood a p"
    "\<forall> p a. blessed p \<longrightarrow> aimsAtGood a p \<longrightarrow> attends a p"
    "\<forall> a p. sins a p \<longrightarrow> chooses a p \<and> \<not> attends a p"
  shows "(\<forall> a. chooses a angel \<longrightarrow> attends a angel) \<and> \<not> (\<exists> a. sins a angel)"
  proof -
    have d: "\<forall>p a. blessed p \<longrightarrow> chooses a p \<longrightarrow> attends a p" using assms(2,3) by blast
    have s: "\<forall>p. blessed p \<longrightarrow> (\<forall>a. \<not> sins a p)" using the_vision_of_goodness_excludes_sin[where blessed=blessed and willedBy=chooses and attendsToGod=attends and sinful=sins, OF d assms(4)] .
    show ?thesis using d s assms(1) by blast
  qed

lemma defectibility_before_confirmation_and_inability_to_sin_in_the_confirmed_state_can_belong_to_one_created_angel:
  fixes angel :: "'person"
    and created originalCanSin nowCanSin free :: "'person \<Rightarrow> bool"
  assumes "created angel"
    "originalCanSin angel"
    "\<not> nowCanSin angel"
    "free angel"
  shows "(created angel \<and> free angel \<and> \<not> nowCanSin angel) \<and> \<not> (\<forall> p. \<not> nowCanSin p \<longrightarrow> \<not> originalCanSin p)"
  using permanent_good_choice_need_not_be_an_original_impossibility_of_sin[where angel=angel and canSinAtCreation=originalCanSin and canSinConfirmed=nowCanSin and choosesFreely=free, OF assms(2,3,4)] assms(1,3) by blast

lemma two_opposed_choices_among_means_can_both_retain_the_same_last_end:
  fixes undertake refrain :: "'kind"
    and canChoose holdsEnd sinful :: "'kind \<Rightarrow> bool"
  assumes "canChoose undertake \<and> canChoose refrain"
    "undertake \<noteq> refrain"
    "\<forall> k. canChoose k \<longrightarrow> holdsEnd k"
    "\<forall> k. sinful k \<longrightarrow> \<not> holdsEnd k"
  shows "(undertake \<noteq> refrain \<and> canChoose undertake \<and> canChoose refrain) \<and> (\<not> sinful undertake \<and> \<not> sinful refrain)"
  using assms by blast

lemma freedom_to_select_distinct_means_in_order_to_an_end_does_not_require_freedom_to_depart_from_the_end:
  fixes first second :: "'kind"
    and openCourse respectsEnd faulty :: "'kind \<Rightarrow> bool"
  assumes "openCourse first \<and> openCourse second"
    "first \<noteq> second"
    "\<forall> k. openCourse k \<longrightarrow> respectsEnd k"
    "\<forall> k. faulty k \<longrightarrow> \<not> respectsEnd k"
  shows "(\<exists> a b. a \<noteq> b \<and> openCourse a \<and> openCourse b) \<and> \<not> (\<exists> k. openCourse k \<and> faulty k)"
  using assms by blast

end
