theory The_Acts_Of_One_Sacrament_And_Their_Order_Toward_Reconciliation
  imports Lombard_Satisfaction_And_Confession_Arguments The_Origin_Of_A_Work_And_The_Two_Readings_Of_Dead_Works
begin

lemma simplicity_of_the_divine_agent_would_exclude_several_material_parts_only_if_it_transferred_to_the_instruments:
  fixes god :: "'d"
    and penance :: "'r"
    and simple :: "'d \<Rightarrow> bool"
    and worksThrough :: "'d \<Rightarrow> 'r \<Rightarrow> bool"
    and withoutParts :: "'r \<Rightarrow> bool"
  assumes "simple god"
    "worksThrough god penance"
    "\<forall> a r. simple a \<longrightarrow> worksThrough a r \<longrightarrow> withoutParts r"
  shows "withoutParts penance"
  using assms by blast

lemma one_and_the_same_agent_can_operate_through_several_distinct_penitential_acts:
  fixes god :: "'d"
    and confession satisfaction :: "'a"
    and simple :: "'d \<Rightarrow> bool"
    and worksThrough :: "'d \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "simple god"
    "worksThrough god confession \<and> worksThrough god satisfaction"
    "confession \<noteq> satisfaction"
  shows "simple god \<and> \<not> (\<forall> x y. worksThrough god x \<longrightarrow> worksThrough god y \<longrightarrow> x = y)"
  using assms by blast

lemma excluding_parts_from_both_the_habit_and_the_rite_would_exhaust_the_two_respects_considered:
  fixes hasParts habitParts ritualParts :: "bool"
  assumes "hasParts \<longrightarrow> habitParts \<or> ritualParts"
    "\<not> habitParts"
    "\<not> ritualParts"
  shows "\<not> hasParts"
  using assms by blast

lemma several_acts_can_be_effects_of_one_habit_and_material_parts_of_the_sacrament:
  fixes contrition confession :: "'a"
    and effectOfHabit constituent :: "'a \<Rightarrow> bool"
  assumes "effectOfHabit contrition \<and> effectOfHabit confession"
    "constituent contrition \<and> constituent confession"
    "contrition \<noteq> confession"
  shows "(effectOfHabit contrition \<and> effectOfHabit confession) \<and> (\<exists> x y. constituent x \<and> constituent y \<and> x \<noteq> y)"
proof -
  have h: "\<exists>x y. constituent x \<and> constituent y \<and> x \<noteq> y" by (rule several_actions_on_the_side_of_the_penitent_can_make_up_the_matter_of_one_sacrament[where contrition=contrition and confession=confession and neededForIntegralMatter=constituent, OF conjunct1[OF assms(2)] conjunct2[OF assms(2)] assms(3)])
  from h assms(1) show ?thesis by blast
qed

lemma an_indivisible_fault_would_exclude_parts_of_penance_if_all_its_parts_had_to_be_parts_of_that_fault:
  fixes partOfPenance partOfFault :: "'a \<Rightarrow> bool"
  assumes "\<forall> x. \<not> partOfFault x"
    "\<forall> x. partOfPenance x \<longrightarrow> partOfFault x"
  shows "\<not> (\<exists> x. partOfPenance x)"
  using assms by blast

lemma distinguishing_the_proper_matter_of_penance_from_its_object_leaves_the_fault_as_remote_matter:
  fixes fault sorrow :: "'x"
    and directedAgainst :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and employed toBeUndone toBeCommitted :: "'x \<Rightarrow> bool"
  assumes "employed sorrow"
    "directedAgainst sorrow fault"
    "toBeUndone fault"
    "\<forall> x. toBeUndone x \<longrightarrow> \<not> toBeCommitted x"
  shows "(\<exists> x y. employed x \<and> directedAgainst x y \<and> toBeUndone y) \<and> \<not> toBeCommitted fault"
  by (rule the_fault_can_be_remote_matter_precisely_because_it_is_to_be_destroyed_by_the_acts_used_as_proximate_matter[where fault=fault and sorrow=sorrow and directedAgainst=directedAgainst and employed=employed and toBeUndone=toBeUndone and toBeCommitted=toBeCommitted, OF assms(1-4)])

lemma the_threefold_requirement_for_perfected_penance_rules_out_completion_by_contrition_and_confession_alone:
  fixes person :: "'p"
    and heart voice work complete :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. complete p \<longrightarrow> heart p \<and> voice p \<and> work p"
    "heart person"
    "voice person"
    "\<not> work person"
  shows "(heart person \<and> voice person \<and> \<not> complete person) \<and> \<not> (\<forall> p. heart p \<longrightarrow> voice p \<longrightarrow> complete p)"
  by (rule the_three_parts_required_for_perfected_penance_distinguish_inward_contrition_confession_and_satisfaction[where penitent=person and heart=heart and voice=voice and work=work and complete=complete, OF assms(1-4)])

lemma several_distinct_acts_required_as_matter_have_the_character_of_material_parts_of_one_penitential_whole:
  fixes contrition confession :: "'a"
    and material required part :: "'a \<Rightarrow> bool"
  assumes "material contrition \<and> required contrition"
    "material confession \<and> required confession"
    "contrition \<noteq> confession"
    "\<forall> a. material a \<longrightarrow> required a \<longrightarrow> part a"
  shows "\<exists> x y. part x \<and> part y \<and> x \<noteq> y"
  using assms by blast

lemma contrition_would_be_excluded_if_every_constituent_had_to_be_sensible_in_its_own_essence:
  fixes contrition :: "'a"
    and inward sensible part :: "'a \<Rightarrow> bool"
  assumes "inward contrition"
    "\<forall> a. inward a \<longrightarrow> \<not> sensible a"
    "\<forall> a. part a \<longrightarrow> sensible a"
  shows "\<not> part contrition"
  using assms by blast

lemma inward_contrition_can_include_a_purpose_of_exterior_confession_and_satisfaction_before_either_is_performed:
  fixes person :: "'p"
    and contrite intendsConfession intendsSatisfaction hasSpoken hasSatisfied :: "'p \<Rightarrow> bool"
  assumes "contrite person"
    "\<forall> p. contrite p \<longrightarrow> intendsConfession p \<and> intendsSatisfaction p"
    "\<not> hasSpoken person \<and> \<not> hasSatisfied person"
  shows "(intendsConfession person \<and> intendsSatisfaction person) \<and> \<not> (hasSpoken person \<or> hasSatisfied person)"
  using assms by blast

lemma the_objection_from_conferred_grace_requires_each_part_to_confer_grace_by_itself:
  fixes satisfaction :: "'a"
    and part givesGraceAlone :: "'a \<Rightarrow> bool"
  assumes "\<not> givesGraceAlone satisfaction"
    "\<forall> a. part a \<longrightarrow> givesGraceAlone a"
  shows "\<not> part satisfaction"
  using assms by blast

lemma satisfaction_intended_and_satisfaction_executed_can_relate_to_the_first_gift_and_its_increase_at_distinct_times:
  fixes inward performance :: "'t"
    and intends executes receives increases :: "'t \<Rightarrow> bool"
  assumes "intends inward \<and> executes performance"
    "\<forall> t. intends t \<longrightarrow> receives t"
    "\<forall> t. executes t \<longrightarrow> increases t"
    "\<not> executes inward"
  shows "(receives inward \<and> increases performance) \<and> inward \<noteq> performance"
  using assms by blast

lemma calling_satisfaction_a_fruit_would_exclude_its_being_a_part_only_within_one_and_the_same_respect:
  fixes satisfaction :: "'x"
    and fruit part :: "'x \<Rightarrow> bool"
  assumes "fruit satisfaction"
    "\<forall> x. fruit x \<longrightarrow> \<not> part x"
  shows "\<not> part satisfaction"
  using assms by blast

lemma the_same_satisfaction_can_be_a_fruit_of_the_habit_and_a_part_of_the_rite_because_the_correlates_differ:
  fixes satisfaction :: "'a"
    and virtue rite :: "'r"
    and fruitOf partOf :: "'a \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "fruitOf satisfaction virtue"
    "partOf satisfaction rite"
    "\<forall> a r. fruitOf a r \<longrightarrow> \<not> partOf a r"
  shows "(fruitOf satisfaction virtue \<and> partOf satisfaction rite) \<and> virtue \<noteq> rite"
  using assms by blast

lemma the_completion_of_a_wrong_in_interior_consent_yields_the_same_sufficiency_for_its_remedy_only_under_a_symmetry_principle:
  fixes consent completesWrong fullRepair :: "bool"
  assumes "consent"
    "consent \<longrightarrow> completesWrong"
    "completesWrong \<longrightarrow> fullRepair"
  shows "fullRepair"
  using assms by blast

lemma a_single_defect_can_spoil_an_act_while_the_corresponding_integral_good_requires_every_constituent:
  fixes person :: "'p"
    and inward spoken performed integral :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. integral p \<longrightarrow> inward p \<and> spoken p \<and> performed p"
    "inward person"
    "spoken person"
    "\<not> performed person"
  shows "inward person \<and> spoken person \<and> \<not> integral person"
proof -
  note h = the_three_parts_required_for_perfected_penance_distinguish_inward_contrition_confession_and_satisfaction[where penitent=person and heart=inward and voice=spoken and work=performed and complete=integral, OF assms(1-4)]
  from h show ?thesis by blast
qed

lemma absolution_is_an_essential_part_on_the_matter_and_form_division_just_as_soul_is_a_form_in_the_human_analogy:
  fixes absolution soul :: "'x"
    and isForm essentialPart :: "'x \<Rightarrow> bool"
  assumes "isForm absolution \<and> isForm soul"
    "\<forall> x. isForm x \<longrightarrow> essentialPart x"
  shows "essentialPart absolution \<and> essentialPart soul"
  using assms by blast

lemma absolution_can_be_a_formal_part_without_adding_a_fourth_entry_to_the_list_of_the_penitents_material_acts:
  fixes absolution :: "'x"
    and ministerial penitentAct formal material :: "'x \<Rightarrow> bool"
  assumes "ministerial absolution \<and> formal absolution"
    "\<forall> x. ministerial x \<longrightarrow> \<not> penitentAct x"
    "\<forall> x. material x \<longrightarrow> penitentAct x"
  shows "formal absolution \<and> \<not> material absolution"
  using assms by blast

lemma reconciliation_of_friendship_requires_a_voluntary_repair_submission_to_the_injured_partys_judgment_and_execution_of_the_determined_repair:
  fixes contrition confession satisfaction :: "'a"
    and willing submission execution :: "'a \<Rightarrow> bool"
    and contrite confesses satisfies :: "'a \<Rightarrow> bool"
  assumes "contrite contrition \<and> confesses confession \<and> satisfies satisfaction"
    "\<forall> a. contrite a \<longrightarrow> willing a"
    "\<forall> a. confesses a \<longrightarrow> submission a"
    "\<forall> a. satisfies a \<longrightarrow> execution a"
  shows "\<exists> x y z. willing x \<and> submission y \<and> execution z"
proof -
  have c: "willing contrition" and f: "submission confession" and s: "execution satisfaction" using assms by blast+
  show ?thesis by (rule reconciliation_joins_the_will_to_repair_submission_to_judgment_and_the_execution_of_repair[where contrition=contrition and confession=confession and satisfaction=satisfaction and purposesReparation=willing and submitsToJudgment=submission and carriesOutDetermination=execution, OF c f s])
qed

end
