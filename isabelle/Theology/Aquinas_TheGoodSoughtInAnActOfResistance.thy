theory Aquinas_TheGoodSoughtInAnActOfResistance
  imports Aquinas_TheImpedimentToDigestionAndTheScopeOfAUniversalCause
begin

lemma isaiahs_accusation_identifies_disobedient_speech_and_deeds_without_making_resistance_to_a_due_good_the_destruction_of_all_order:
  fixes speech deed :: "'act"
    and againstDue withinOrder :: "'act \<Rightarrow> bool"
  assumes "againstDue speech \<and> againstDue deed"
    "withinOrder speech \<and> withinOrder deed"
  shows "(\<exists> a. againstDue a \<and> withinOrder a) \<and> \<not> (\<forall> a. againstDue a \<longrightarrow> \<not> withinOrder a)"
  using assms by blast

lemma a_just_penalty_entails_a_breach_of_a_requirement_only_under_the_principle_that_punishment_without_such_a_breach_is_unjust:
  fixes offender :: "'person"
    and punished :: "'person \<Rightarrow> bool"
    and breached :: "'person \<Rightarrow> 'rule \<Rightarrow> bool"
  assumes "punished offender"
    "\<forall> p. (\<not> (\<exists> r. breached p r)) \<longrightarrow> \<not> punished p"
  shows "\<exists> r. breached offender r"
  using assms by blast

lemma one_governed_agent_opposing_another_gives_a_conflict_among_subjects_without_yielding_an_agent_outside_the_whole:
  fixes one other :: "'being"
    and fights :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and governed :: "'being \<Rightarrow> bool"
  assumes "fights one other"
    "\<forall> p. governed p"
  shows "(\<exists> p q. governed p \<and> governed q \<and> fights p q) \<and> \<not> (\<forall> p q. fights p q \<longrightarrow> \<not> governed p)"
  using assms by blast

lemma boethiuss_two_steps_exclude_both_willing_to_resist_the_universal_good_and_an_effective_power_to_overcome_it:
  fixes sufficiency :: "nat"
    and availablePower :: "'agent \<Rightarrow> nat"
    and seeksGood willsOpposition effectiveOpponent :: "'agent \<Rightarrow> bool"
  assumes "\<forall> a. seeksGood a"
    "\<forall> a. seeksGood a \<longrightarrow> \<not> willsOpposition a"
    "\<forall> a. availablePower a \<le> sufficiency"
    "\<forall> a. effectiveOpponent a \<longrightarrow> sufficiency < availablePower a"
  shows "(\<forall> a. \<not> willsOpposition a) \<and> \<not> (\<exists> a. effectiveOpponent a)"
  using assms leD by metis

lemma a_deliberately_wrong_act_can_seek_a_particular_apparent_good_and_thereby_presuppose_the_order_to_good:
  fixes deed :: "'act"
    and chosen seeksGood withinOrder missesDue :: "'act \<Rightarrow> bool"
  assumes "chosen deed"
    "\<forall> a. chosen a \<longrightarrow> seeksGood a"
    "\<forall> a. seeksGood a \<longrightarrow> withinOrder a"
    "missesDue deed"
  shows "(seeksGood deed \<and> withinOrder deed \<and> missesDue deed) \<and> \<not> (\<forall> a. missesDue a \<longrightarrow> \<not> withinOrder a)"
  using voluntary_pursuit_of_a_good_presupposes_the_universal_order[where action=deed and freelyChosen=chosen and seeksApparentGood=seeksGood and takesPartInOrder=withinOrder, OF assms(1,2,3)] assms by blast

lemma one_first_source_can_impress_different_inclinations_while_natural_and_voluntary_agents_act_through_their_own_respective_principles:
  fixes naturalAgent chooser :: "'being"
    and nature will :: "'mode"
    and modeOf :: "'being \<Rightarrow> 'mode"
    and impressed :: "'mode \<Rightarrow> bool"
    and movesThrough :: "'being \<Rightarrow> 'mode \<Rightarrow> bool"
  assumes "modeOf naturalAgent = nature \<and> modeOf chooser = will"
    "nature \<noteq> will"
    "\<forall> p. impressed (modeOf p)"
    "\<forall> p. movesThrough p (modeOf p)"
  shows "(impressed nature \<and> impressed will) \<and> (movesThrough naturalAgent nature \<and> movesThrough chooser will) \<and> naturalAgent \<noteq> chooser"
  using assms by metis

lemma the_good_which_makes_an_offense_choiceworthy_to_the_offender_can_differ_from_the_good_due_under_the_offenders_status:
  fixes apparent due :: "'good"
    and pursued appropriate violated :: "'good \<Rightarrow> bool"
    and punishable :: "bool"
  assumes "pursued apparent"
    "appropriate due \<and> violated due"
    "\<forall> g. violated g \<longrightarrow> \<not> pursued g"
    "\<forall> g. appropriate g \<longrightarrow> violated g \<longrightarrow> punishable"
  shows "(pursued apparent \<and> appropriate due \<and> punishable) \<and> apparent \<noteq> due"
  using assms by metis

lemma opposition_to_one_particular_cause_requires_a_further_transfer_to_become_opposition_to_the_universal_cause:
  fixes struggle :: "'event"
    and impeded other :: "'cause"
    and inCause :: "'event \<Rightarrow> 'cause \<Rightarrow> bool"
    and whole :: "'event \<Rightarrow> bool"
  assumes "\<not> inCause struggle impeded"
    "inCause struggle other"
    "\<forall> e c. inCause e c \<longrightarrow> whole e"
  shows "(\<not> inCause struggle impeded \<and> whole struggle) \<and> \<not> (\<forall> e. \<not> inCause e impeded \<longrightarrow> \<not> whole e)"
  using an_event_outside_one_particular_order_can_remain_in_universal_order[where event=struggle and particularOrder=impeded and other=other and within=inCause and universal=whole, OF assms] by blast

end
