theory Aquinas_TheNeedForAGuardianAndTheFreedomOfTheOneGuarded
  imports Aquinas_FiveExecutingOrdersAndTheTwoReadingsOfDanielsThousands Attention_Appearance_And_The_Practical_Rule_Under_Passion
begin

lemma success_in_one_case_of_self_government_does_not_secure_every_practical_application_of_a_known_rule:
  fixes ordinary hard :: "'case"
    and knowsRule avoidsWrong :: "'case \<Rightarrow> bool"
  assumes "\<forall> c. knowsRule c"
    "avoidsWrong ordinary"
    "\<not> avoidsWrong hard"
  shows "((\<exists> c. knowsRule c \<and> avoidsWrong c) \<and> (\<exists> c. knowsRule c \<and> \<not> avoidsWrong c)) \<and> \<not> (\<forall> c. knowsRule c \<longrightarrow> avoidsWrong c)"
  using assms by blast

lemma the_keeper_of_israel_can_protect_a_person_at_every_time_while_using_an_appointed_minister_at_a_particular_time:
  fixes journey :: "'occasion"
    and watched assisted delegated :: "'occasion \<Rightarrow> bool"
  assumes "\<forall> t. watched t"
    "delegated journey"
    "\<forall> t. delegated t \<longrightarrow> assisted t"
  shows "(watched journey \<and> assisted journey) \<and> \<not> (\<forall> t. watched t \<longrightarrow> \<not> assisted t)"
  using assms by blast

lemma a_penalty_for_losing_a_prisoner_depends_on_the_terms_of_that_charge_and_cannot_be_transferred_to_every_guardian:
  fixes prisoner ward :: "'case"
    and lost guaranteed warned fulfilled :: "'case \<Rightarrow> bool"
  assumes "lost prisoner \<and> guaranteed prisoner"
    "\<forall> c. guaranteed c \<longrightarrow> lost c \<longrightarrow> \<not> fulfilled c"
    "lost ward \<and> warned ward"
    "\<forall> c. warned c \<longrightarrow> fulfilled c"
  shows "(\<not> fulfilled prisoner \<and> fulfilled ward \<and> lost ward) \<and> \<not> (\<forall> c. lost c \<longrightarrow> \<not> fulfilled c)"
  using assms by blast

lemma a_command_to_guard_the_traveler_on_his_ways_does_not_command_the_traveler_to_create_a_danger_to_test_that_protection:
  fixes traveler angel :: "'person"
    and guard leap :: "'act"
    and commissioned :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
    and forbidden :: "'person \<Rightarrow> 'act \<Rightarrow> bool"
  assumes "commissioned angel guard"
    "forbidden traveler leap"
    "\<forall> x d. forbidden x d \<longrightarrow> \<not> commissioned x d"
  shows "(commissioned angel guard \<and> \<not> commissioned traveler leap) \<and> \<not> (commissioned angel guard \<longrightarrow> commissioned traveler leap)"
  using assms by blast

lemma angelic_service_to_christ_can_be_for_the_good_of_his_members_without_making_the_messengers_his_superiors:
  fixes christ messenger disciple :: "'agent"
    and helps higher directsAsGuardian :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and benefits :: "'agent \<Rightarrow> bool"
  assumes "helps messenger christ \<and> benefits disciple"
    "higher christ messenger"
    "\<forall> x y. higher x y \<longrightarrow> \<not> higher y x"
    "\<forall> x y. directsAsGuardian x y \<longrightarrow> higher x y"
  shows "(helps messenger christ \<and> benefits disciple \<and> \<not> directsAsGuardian messenger christ) \<and> \<not> (\<forall> x y. helps x y \<longrightarrow> directsAsGuardian x y)"
  using assms by blast

lemma instability_in_either_practical_judgment_or_desire_can_call_for_the_direction_of_a_guardian_under_the_providential_rule:
  fixes thinker lover :: "'person"
    and judgmentFails desireFails liable needs guarded :: "'person \<Rightarrow> bool"
  assumes "judgmentFails thinker \<and> desireFails lover"
    "\<forall> x. judgmentFails x \<or> desireFails x \<longrightarrow> liable x"
    "\<forall> x. liable x \<longrightarrow> needs x"
    "\<forall> x. needs x \<longrightarrow> guarded x"
  shows "(guarded thinker \<and> guarded lover) \<and> (\<forall> x. judgmentFails x \<or> desireFails x \<longrightarrow> needs x)"
  proof -
    have applyGuard: "\<forall> x. (judgmentFails x \<or> desireFails x) \<longrightarrow> guarded x"
    proof (intro allI impI)
      fix x assume failure: "judgmentFails x \<or> desireFails x"
      have exposed: "liable x" using assms(2) failure by blast
      show "guarded x" by (rule variable_practical_judgment_can_call_for_stable_guidance[where pilgrim=x and liableToErr=liable and needsDirection=needs and receivesGuard=guarded, OF exposed assms(3,4)])
    qed
    show ?thesis using applyGuard assms(1-3) by blast
  qed

lemma retaining_a_general_rule_during_a_mistaken_particular_judgment_leaves_room_for_help_in_applying_it:
  fixes wayfarer :: "'person"
    and habitual activeRule mistaken advised :: "'person \<Rightarrow> bool"
  assumes "habitual wayfarer"
    "mistaken wayfarer"
    "\<forall> a. mistaken a \<longrightarrow> \<not> activeRule a"
    "advised wayfarer"
  shows "(habitual wayfarer \<and> \<not> activeRule wayfarer \<and> advised wayfarer) \<and> \<not> (\<forall> a. habitual a \<longrightarrow> activeRule a)"
  using retaining_the_universal_habit_and_currently_judging_a_particular_falsely_does_not_require_two_conflicting_actual_judgments[where agent=wayfarer and habitual=habitual and activeUniversal=activeRule and contraryActual=mistaken, OF assms(1-3)] assms(4) by blast

lemma the_infusion_of_a_good_inclination_and_the_teaching_of_a_practical_means_can_contribute_to_a_single_good_act:
  fixes god angel pupil :: "'agent"
    and infuses teaches :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and inclined knowsWay goodAct :: "'agent \<Rightarrow> bool"
  assumes "infuses god pupil"
    "teaches angel pupil"
    "\<forall> a p. infuses a p \<longrightarrow> inclined p"
    "\<forall> a p. teaches a p \<longrightarrow> knowsWay p"
    "\<forall> p. inclined p \<longrightarrow> knowsWay p \<longrightarrow> goodAct p"
    "\<forall> a p. infuses a p \<longrightarrow> a = god"
    "angel \<noteq> god"
  shows "(inclined pupil \<and> knowsWay pupil \<and> goodAct pupil) \<and> \<not> infuses angel pupil \<and> \<not> (\<forall> a p. teaches a p \<longrightarrow> infuses a p)"
  using assms by blast

lemma the_rejection_of_a_guardians_faithful_warning_supplies_a_loss_whose_occurrence_alone_does_not_establish_negligence:
  fixes refused :: "'occasion"
    and warned accepts lost dutyFulfilled negligent :: "'occasion \<Rightarrow> bool"
  assumes "warned refused"
    "\<not> accepts refused"
    "lost refused"
    "\<forall> t. warned t \<longrightarrow> dutyFulfilled t"
    "\<forall> t. negligent t \<longrightarrow> \<not> dutyFulfilled t"
  shows "(dutyFulfilled refused \<and> \<not> accepts refused \<and> lost refused \<and> \<not> negligent refused) \<and> \<not> (\<forall> t. lost t \<longrightarrow> negligent t)"
  using assms by blast

end
