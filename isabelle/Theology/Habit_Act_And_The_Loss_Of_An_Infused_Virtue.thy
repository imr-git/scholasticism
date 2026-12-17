theory Habit_Act_And_The_Loss_Of_An_Infused_Virtue
  imports Moral_Virtue_Connection The_Opposites_Of_Virtue_And_The_Senses_Of_Nature
begin

lemma a_duration_measure_ranks_the_enduring_vice_above_a_passing_bad_act:
  fixes habit act :: "'d"
    and outlasts worse :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "outlasts habit act"
    "\<forall> x y. outlasts x y \<longrightarrow> worse x y"
  shows "worse habit act"
  using assms by blast

lemma the_duration_of_a_disposition_and_the_moral_actuality_of_its_exercise_can_have_opposite_orders:
  fixes habit act :: "'d"
    and outlasts worseByActuality :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "outlasts habit act"
    "worseByActuality act habit"
    "\<forall> x y. worseByActuality x y \<longrightarrow> \<not> worseByActuality y x"
  shows "(outlasts habit act \<and> worseByActuality act habit) \<and> \<not> (\<forall> x y. outlasts x y \<longrightarrow> worseByActuality x y)"
  using assms by blast

lemma the_possibility_of_many_bad_acts_ranks_a_habit_as_many_actual_evils_only_given_a_transfer_from_power_to_act:
  fixes habit :: "'d"
    and canYieldMany containsActualMany worseThanOne :: "'d \<Rightarrow> bool"
  assumes "canYieldMany habit"
    "\<forall> d. canYieldMany d \<longrightarrow> containsActualMany d"
    "\<forall> d. containsActualMany d \<longrightarrow> worseThanOne d"
  shows "worseThanOne habit"
  using assms by blast

lemma a_habit_can_be_capable_of_two_acts_while_neither_of_them_is_being_performed:
  fixes habit :: "'h"
    and first second :: "'a"
    and canProduce performing :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "canProduce habit first \<and> canProduce habit second"
    "\<not> performing habit first \<and> \<not> performing habit second"
    "first \<noteq> second"
  shows "(first \<noteq> second \<and> canProduce habit first \<and> canProduce habit second) \<and> \<not> (\<forall> a. canProduce habit a \<longrightarrow> performing habit a)"
  using assms by blast

lemma taking_every_cause_as_prior_in_moral_specification_would_give_the_productive_habit_priority_over_its_act:
  fixes habit act :: "'d"
    and produces priorInValue :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "produces habit act"
    "\<forall> x y. produces x y \<longrightarrow> priorInValue x y"
  shows "priorInValue habit act"
  using assms by blast

lemma a_habit_can_be_efficient_cause_of_an_act_while_that_act_supplies_the_end_by_which_the_habit_is_evaluated:
  fixes habit act :: "'d"
    and produces givesEnd measures :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "produces habit act"
    "givesEnd act habit"
    "\<forall> x y. givesEnd x y \<longrightarrow> measures x y"
  shows "produces habit act \<and> measures act habit"
  using assms by blast

lemma the_different_judgments_about_a_committed_deed_and_an_unexercised_habit_support_the_priority_of_the_deed_under_the_counterauthoritys_criterion:
  fixes deed idleHabit :: "'d"
    and answerable :: "'d \<Rightarrow> bool"
    and worseUnderThisTest :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "answerable deed \<and> \<not> answerable idleHabit"
    "\<forall> x y. answerable x \<longrightarrow> \<not> answerable y \<longrightarrow> worseUnderThisTest x y"
  shows "worseUnderThisTest deed idleHabit \<and> deed \<noteq> idleHabit"
  using assms by metis

lemma the_act_measures_the_habit_that_is_named_bad_from_its_inclination_toward_that_act:
  fixes habit act :: "'d"
    and inclines denominator priorInBadness :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "inclines habit act"
    "\<forall> h a. inclines h a \<longrightarrow> denominator a h"
    "\<forall> a h. denominator a h \<longrightarrow> priorInBadness a h"
  shows "denominator act habit \<and> priorInBadness act habit"
proof -
  note measure = the_act_gives_the_habit_its_moral_character[where vice=habit and evilAct=act and inclines=inclines and denominator=denominator and priorInBadness=priorInBadness, OF assms]
  from measure assms(1,2) show ?thesis by blast
qed

lemma incompatibility_of_contraries_would_exclude_the_habit_only_if_the_bad_act_were_its_direct_contrary:
  fixes person :: "'p"
    and sin retainedVirtue :: "'p \<Rightarrow> bool"
  assumes "sin person"
    "\<forall> p. sin p \<longrightarrow> \<not> retainedVirtue p"
  shows "\<not> retainedVirtue person"
  using assms by blast

lemma a_bad_act_excludes_the_opposite_good_act_while_the_person_can_still_possess_a_habit_whose_exercise_was_omitted:
  fixes person :: "'p"
    and sinfulAct goodAct acquiredHabit :: "'p \<Rightarrow> bool"
  assumes "sinfulAct person \<and> acquiredHabit person"
    "\<forall> p. sinfulAct p \<longrightarrow> \<not> goodAct p"
  shows "(acquiredHabit person \<and> \<not> goodAct person) \<and> \<not> (\<forall> p. acquiredHabit p \<longrightarrow> goodAct p)"
  using assms by blast

lemma increasing_badness_would_preserve_incompatibility_only_on_a_monotonicity_assumption:
  fixes vice act :: "'d"
    and excludesVirtue :: "'d \<Rightarrow> bool"
    and worse :: "'d \<Rightarrow> 'd \<Rightarrow> bool"
  assumes "excludesVirtue vice"
    "worse act vice"
    "\<forall> x y. worse x y \<longrightarrow> excludesVirtue y \<longrightarrow> excludesVirtue x"
  shows "excludesVirtue act"
  using assms by blast

lemma the_corresponding_pairs_are_vice_and_virtue_as_habits_and_contrary_actions_as_acts:
  fixes person :: "'p"
    and vicious virtuousHabit sinfulAct goodAct :: "'p \<Rightarrow> bool"
  assumes "virtuousHabit person \<and> sinfulAct person"
    "\<forall> p. virtuousHabit p \<longrightarrow> \<not> vicious p"
    "\<forall> p. sinfulAct p \<longrightarrow> \<not> goodAct p"
  shows "(virtuousHabit person \<and> \<not> vicious person) \<and> (sinfulAct person \<and> \<not> goodAct person)"
  using assms by blast

lemma a_necessary_operation_of_an_intact_natural_power_would_exclude_failure_in_a_rational_action_only_by_analogy:
  fixes agent :: "'p"
    and intact error :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. intact p \<longrightarrow> \<not> error p"
    "error agent"
  shows "\<not> intact agent"
  using assms by blast

lemma the_difference_between_a_necessary_effect_and_a_voluntary_exercise_limits_the_natural_analogy:
  fixes rational natural :: "'p"
    and intact suitableAct necessary :: "'p \<Rightarrow> bool"
  assumes "intact natural \<and> necessary natural"
    "intact rational \<and> \<not> suitableAct rational"
    "\<forall> p. necessary p \<longrightarrow> intact p \<longrightarrow> suitableAct p"
  shows "suitableAct natural \<and> \<not> necessary rational"
  using assms by blast

lemma the_analogy_between_generation_and_destruction_by_contrary_practices_excludes_the_loss_of_an_acquired_virtue_by_one_act:
  fixes acquired :: "'h"
    and oneActCreates oneActDestroys :: "'h \<Rightarrow> bool"
  assumes "\<not> oneActCreates acquired"
    "\<forall> h. oneActDestroys h \<longrightarrow> oneActCreates h"
  shows "\<not> oneActDestroys acquired"
  using assms by blast

lemma a_mortal_fault_can_leave_the_habit_of_assent_while_excluding_formed_faith_and_infused_moral_virtue:
  fixes person :: "'p"
    and mortal charity infused assents rightlyWills formed :: "'p \<Rightarrow> bool"
  assumes "mortal person"
    "\<forall> p. mortal p \<longrightarrow> \<not> charity p"
    "\<forall> p. infused p \<longrightarrow> charity p"
    "assents person"
    "\<forall> p. formed p \<longrightarrow> rightlyWills p"
    "\<forall> p. rightlyWills p \<longrightarrow> charity p"
  shows "(assents person \<and> \<not> formed person) \<and> \<not> infused person"
proof -
  have noLove: "\<not> charity person" using assms(1,2) by blast
  note faith = unformed_faith_lacks_the_perfection_of_virtue[where a=person and assents=assents and charity=charity and rightlyWills=rightlyWills and formed=formed, OF assms(4) noLove assms(5,6)]
  note virtue = mortal_sin_excludes_virtue_depending_on_charity[where a=person and mortal=mortal and charity=charity and infusedMoral=infused, OF assms(1-3)]
  from faith virtue show ?thesis by (rule conjI)
qed

end
