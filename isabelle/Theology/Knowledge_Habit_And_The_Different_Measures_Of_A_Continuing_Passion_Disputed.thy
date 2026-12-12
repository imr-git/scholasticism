theory Knowledge_Habit_And_The_Different_Measures_Of_A_Continuing_Passion_Disputed
  imports Occasions_Of_Passion_Personal_Choice_And_The_Need_For_Help_Disputed
begin

lemma lukes_servant_example_needs_the_same_explanation_of_ignorance_before_comparing_two_choices:
  fixes causalIgnorance whollyInvoluntary voluntary culpable :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "causalIgnorance caseAtIssue"
    "\<forall> a. causalIgnorance a \<longrightarrow> whollyInvoluntary a"
    "\<forall> a. whollyInvoluntary a \<longrightarrow> \<not> voluntary a"
    "\<forall> a. culpable a \<longrightarrow> voluntary a"
  shows "\<not> culpable caseAtIssue"
  by (rule involuntary_causal_ignorance_can_excuse_entirely[where causalInvoluntaryIgnorance=causalIgnorance and whollyInvoluntary=whollyInvoluntary and voluntary=voluntary and culpable=culpable and a=caseAtIssue, OF assms])

lemma inability_to_correct_a_choice_by_information_alone_does_not_make_every_kind_of_correction_futile:
  fixes knows correctedByInformation benefitsFromSupport :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "knows person"
    "\<not> correctedByInformation person"
    "benefitsFromSupport person"
  shows "knows person \<and> \<not> (\<forall> p. \<not> correctedByInformation p \<longrightarrow> \<not> benefitsFromSupport p)"
  using assms by blast

lemma greater_sensory_intensity_in_one_agent_leaves_open_a_more_settled_will_in_another:
  fixes strongerSensory moreSettledChoice :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and impulsive habitual :: "'p"
  assumes "strongerSensory impulsive habitual"
    "\<not> moreSettledChoice impulsive habitual"
  shows "\<not> (\<forall> p q. strongerSensory p q \<longrightarrow> moreSettledChoice p q)"
  using assms by blast

lemma the_comparison_by_impenitence_depends_on_the_stability_of_the_wrongly_chosen_end:
  fixes moreSettled graverDisposition :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and habitual transient :: "'a"
  assumes "moreSettled habitual transient"
    "\<forall> a b. moreSettled a b \<longrightarrow> graverDisposition a b"
  shows "graverDisposition habitual transient"
  by (rule a_settled_choice_can_mark_a_graver_disposition_than_a_passing_impulse[where moreSettledInWrong=moreSettled and graverDisposition=graverDisposition and habitual=habitual and impulsive=transient, OF assms])

lemma a_mistake_about_what_to_do_now_can_preserve_the_end_which_a_habitual_mistake_itself_corrupts:
  fixes wrongParticular correctEnd prolonged :: "'a \<Rightarrow> bool"
    and impulsive habitual :: "'a"
  assumes "wrongParticular impulsive \<and> correctEnd impulsive \<and> \<not> prolonged impulsive"
    "\<not> correctEnd habitual \<and> prolonged habitual"
  shows "(correctEnd impulsive \<and> \<not> correctEnd habitual) \<and> (\<not> prolonged impulsive \<and> prolonged habitual) \<and> wrongParticular impulsive"
  using assms by blast

lemma recovering_from_a_habitually_mistaken_end_needs_more_than_identifying_a_passing_mistake_about_a_means:
  fixes recovered correctsEnd overcomesHabit :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<forall> p. recovered p \<longrightarrow> correctsEnd p"
    "\<forall> p. recovered p \<longrightarrow> overcomesHabit p"
    "\<not> correctsEnd person \<or> \<not> overcomesHabit person"
  shows "\<not> recovered person"
  using assms by blast

lemma the_intensity_of_passion_can_mitigate_control_or_manifest_an_intense_choice_according_to_its_order:
  fixes diminishes manifests mitigates indicates :: "'a \<Rightarrow> bool"
    and earlier later :: "'a"
  assumes "diminishes earlier"
    "manifests later"
    "\<forall> a. diminishes a \<longrightarrow> mitigates a"
    "\<forall> a. manifests a \<longrightarrow> indicates a"
  shows "mitigates earlier \<and> indicates later"
  by (rule the_order_of_passion_to_choice_changes_its_significance[where diminishesControl=diminishes and manifestsChoice=manifests and mitigates=mitigates and indicatesIntensity=indicates and antecedent=earlier and consequent=later, OF assms])

lemma a_general_claim_that_one_passion_is_harder_to_resist_needs_a_time_scale:
  fixes higherPeak greaterTotal :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and anger desire :: "'p"
  assumes "higherPeak anger desire"
    "\<not> greaterTotal anger desire"
  shows "\<not> (\<forall> a b. higherPeak a b \<longrightarrow> greaterTotal a b)"
  using assms by blast

lemma speaking_of_a_passion_as_without_reason_does_not_in_itself_satisfy_the_premises_for_total_excuse:
  fixes unwilled totalLoss whollyInvoluntary voluntary culpable :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "unwilled act"
    "totalLoss act"
    "\<forall> a. unwilled a \<longrightarrow> totalLoss a \<longrightarrow> whollyInvoluntary a"
    "\<forall> a. whollyInvoluntary a \<longrightarrow> \<not> voluntary a"
    "\<forall> a. culpable a \<longrightarrow> voluntary a"
  shows "\<not> culpable act"
  by (rule unwilled_total_loss_of_reason_excuses[where unwilled=unwilled and totalLoss=totalLoss and whollyInvoluntary=whollyInvoluntary and voluntary=voluntary and culpable=culpable and a=act, OF assms])

lemma a_comparison_by_the_injury_done_in_the_resulting_act_does_not_automatically_rank_the_passions_themselves:
  fixes graverByPassion graverByHarm :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and desire anger :: "'a"
  assumes "graverByPassion desire anger"
    "graverByHarm anger desire"
    "\<forall> a b. graverByHarm a b \<longrightarrow> \<not> graverByHarm b a"
  shows "\<not> (\<forall> a b. graverByPassion a b \<longrightarrow> graverByHarm a b)"
  by (rule passion_and_resulting_harm_can_reverse_a_comparison_of_incontinence[where graverByPassion=graverByPassion and graverByHarm=graverByHarm and lust=desire and anger=anger, OF assms])

lemma the_aristotelian_comparison_of_disgrace_by_passion_leaves_room_for_greater_harm_from_anger:
  fixes byPassion byHarm :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and desire anger :: "'a"
  assumes "byPassion desire anger"
    "byHarm anger desire"
    "\<forall> a b. byHarm a b \<longrightarrow> \<not> byHarm b a"
  shows "\<not> (\<forall> a b. byPassion a b \<longrightarrow> byHarm a b)"
  by (rule passion_and_resulting_harm_can_reverse_a_comparison_of_incontinence[where graverByPassion=byPassion and graverByHarm=byHarm and lust=desire and anger=anger, OF assms])

lemma a_short_sharp_impulse_and_a_milder_sustained_pressure_can_reverse_the_peak_and_total_rankings: "(4::nat) > 2 \<and> (2 + 2 + 2 :: nat) > 4 + 0 + 0" by simp

lemma a_passion_with_no_rational_ground_need_not_destroy_the_capacity_for_judgment:
  fixes arisesFromReason retainsJudgment :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "\<not> arisesFromReason episode"
    "retainsJudgment episode"
  shows "\<not> (\<forall> a. \<not> arisesFromReason a \<longrightarrow> \<not> retainsJudgment a)"
  using assms by blast

lemma the_objection_about_injury_succeeds_for_the_comparison_by_consequences:
  fixes byPassion byHarm :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and desire anger :: "'a"
  assumes "byPassion desire anger"
    "byHarm anger desire"
    "\<forall> a b. byHarm a b \<longrightarrow> \<not> byHarm b a"
  shows "byPassion desire anger \<and> byHarm anger desire \<and> \<not> byHarm desire anger"
  using assms by blast

end
