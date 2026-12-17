theory Aquinas_EqualPowerAndTheOriginOfItsExercise
  imports Aquinas_ThreeAccountsOfPersonalIndwelling
begin

lemma measuring_power_by_unreceived_origin_would_make_the_father_greater_in_power:
  fixes father son :: "'person"
    and fromSelf :: "'person \<Rightarrow> bool"
    and canDo :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "fromSelf father"
    "\<not> fromSelf son"
    "\<forall> a b. fromSelf a \<longrightarrow> \<not> fromSelf b \<longrightarrow> (\<exists> w. canDo a w \<and> \<not> canDo b w)"
  shows "(\<exists> w. canDo father w \<and> \<not> canDo son w) \<and> \<not> (\<forall> w. canDo father w \<longrightarrow> canDo son w)"
  using assms by blast

lemma the_command_and_instruction_texts_yield_inferiority_only_if_the_relation_also_ranks_power:
  fixes father son :: "'person"
    and commands demonstratesTo listens :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and rank :: "'person \<Rightarrow> nat"
  assumes "commands father son"
    "demonstratesTo father son \<and> listens son father"
    "(\<forall> x y. commands x y \<longrightarrow> rank y < rank x) \<or> (\<forall> x y. demonstratesTo x y \<longrightarrow> listens y x \<longrightarrow> rank y < rank x)"
  shows "rank son < rank father \<and> rank son \<noteq> rank father"
  proof -
    have lt: "rank son < rank father" using assms by blast
    then show ?thesis by simp
  qed

lemma treating_ability_to_beget_as_an_object_of_power_required_of_every_person_would_exclude_the_sons_equal_power:
  fixes father son :: "'person"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and samePower :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> x. \<not> begets son x"
    "\<forall> p q. samePower p q \<longrightarrow> (\<exists> x. begets p x) \<longrightarrow> (\<exists> y. begets q y)"
  shows "\<not> samePower father son \<and> (\<exists> p. begets p son)"
  using assms by blast

lemma whatever_work_the_father_performs_is_performed_by_the_son_in_the_same_manner_in_johns_testimony:
  fixes father son :: "'person"
    and performs :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and manner :: "'person \<Rightarrow> 'kind \<Rightarrow> 'kind"
  assumes "\<forall> w. performs father w \<longrightarrow> performs son w \<and> manner son w = manner father w"
  shows "\<not> (\<exists> w. performs father w \<and> \<not> performs son w) \<and> \<not> (\<exists> w. performs father w \<and> manner son w \<noteq> manner father w)"
  using assms by blast

lemma equal_filial_perfection_carries_the_same_range_of_agency_and_the_same_reason_applies_to_the_spirit:
  fixes father son spirit :: "'person"
    and perfection :: "'person \<Rightarrow> nat"
    and sourceDefect develops :: "'person \<Rightarrow> bool"
    and openAt :: "nat \<Rightarrow> 'kind \<Rightarrow> bool"
    and canDo :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "perfection son \<le> perfection father"
    "\<forall> p. perfection p < perfection father \<longrightarrow> sourceDefect p \<or> develops p"
    "\<forall> p. \<not> sourceDefect p"
    "\<forall> p. \<not> develops p"
    "perfection spirit = perfection father"
    "\<forall> p w. canDo p w \<longleftrightarrow> openAt (perfection p) w"
  shows "perfection son = perfection father \<and> (\<forall> w. canDo son w \<longleftrightarrow> canDo father w) \<and> (\<forall> w. canDo spirit w \<longleftrightarrow> canDo son w)"
  proof -
    have no: "\<not> (perfection son < perfection father)" using the_two_created_causes_of_incomplete_filial_perfection_are_absent_in_divine_generation[where lessThanFather="\<lambda>p. perfection p < perfection father" and defectiveSource=sourceDefect and developing=develops, OF assms(2,3,4)] by blast
    have eq: "perfection son = perfection father" using no assms(1) by simp
    show ?thesis using eq assms(5,6) by simp
  qed

lemma the_son_can_act_by_his_own_power_received_from_the_father_in_every_work_the_father_does:
  fixes father son :: "'person"
    and actsByOwnPower received powerFromSelf :: "'person \<Rightarrow> bool"
    and works :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actsByOwnPower son"
    "received son"
    "\<forall> p. powerFromSelf p \<longrightarrow> \<not> received p"
    "\<forall> w. works father w \<longrightarrow> works son w"
  shows "(\<forall> w. works father w \<longrightarrow> works son w) \<and> \<not> powerFromSelf son \<and> \<not> (\<forall> p. actsByOwnPower p \<longrightarrow> powerFromSelf p)"
  using acting_by_ones_own_natural_power_does_not_require_having_that_power_from_oneself[where son=son and actsByOwnPower=actsByOwnPower and receivedPower=received and powerFromSelf=powerFromSelf, OF assms(1,2,3)] assms(2,3,4) by blast

lemma the_sea_and_the_creation_of_the_world_exclude_two_readings_of_the_whole_verse_through_the_assumed_humanity:
  fixes sea creation :: "'kind"
    and sonHuman fatherPreviouslyBodily fatherWorks :: "'kind \<Rightarrow> bool"
  assumes "sonHuman sea \<and> \<not> fatherPreviouslyBodily sea"
    "fatherWorks creation \<and> \<not> sonHuman creation"
  shows "\<not> (\<forall> w. sonHuman w \<longrightarrow> fatherPreviouslyBodily w) \<and> \<not> (\<forall> w. fatherWorks w \<longrightarrow> sonHuman w)"
  using assms by blast

lemma an_eternal_communication_of_knowledge_rules_out_the_stage_of_ignorance_required_by_learning:
  fixes fatherKnows given :: "'kind \<Rightarrow> bool"
    and sonKnowsAt :: "nat \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> w. fatherKnows w \<longrightarrow> given w"
    "\<forall> w. given w \<longrightarrow> (\<forall> t. sonKnowsAt t w)"
  shows "(\<forall> w. fatherKnows w \<longrightarrow> (\<forall> t. sonKnowsAt t w)) \<and> \<not> (\<exists> w t. fatherKnows w \<and> \<not> sonKnowsAt t w)"
  using assms by blast

lemma obedience_to_the_command_in_the_assumed_humanity_does_not_cancel_knowledge_and_will_communicated_in_generation:
  fixes son :: "'person"
    and work :: "'kind"
    and obeysHuman knowsEternally willsEternally :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "obeysHuman son work"
    "knowsEternally son work \<and> willsEternally son work"
  shows "(obeysHuman son work \<and> knowsEternally son work) \<and> \<not> (\<forall> p w. obeysHuman p w \<longrightarrow> \<not> knowsEternally p w \<or> \<not> willsEternally p w)"
  using assms by blast

lemma one_power_held_in_giving_and_receiving_does_not_distribute_the_relation_of_begetting_to_both_persons:
  fixes father son :: "'person"
    and power :: "'person \<Rightarrow> 'kind"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and omnipotence :: "'kind \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> p. \<not> begets son p"
    "power father = power son"
    "omnipotence (power father)"
  shows "((\<exists> x. begets x son) \<and> omnipotence (power son)) \<and> \<not> (\<forall> p. omnipotence (power p) \<longrightarrow> (\<exists> x. begets p x))"
  using the_active_passive_and_impersonal_readings_of_the_gerund_predicate_different_things_of_the_son[where father=father and son=son and naturalPower=power and begets=begets and commonPower=omnipotence, OF assms(1,2,3,4)] by blast

end
