theory Aquinas_TheCarpenterTheInstrumentAndTheOrderOfCauses
  imports Aquinas_TheUniversalGoodAndAnInclinationReceivedWithinTheWill
begin

lemma the_sufficiency_of_the_first_agent_excludes_the_secondary_agents_work_only_if_every_additional_cause_is_redundant:
  fixes workToday :: "'act"
    and provided secondActs :: "'act \<Rightarrow> bool"
  assumes "provided workToday"
    "secondActs workToday"
  shows "(provided workToday \<and> secondActs workToday) \<and> \<not> (\<forall> a. provided a \<longrightarrow> \<not> secondActs a)"
  using assms by blast

lemma the_number_of_the_act_does_not_itself_determine_the_number_of_distinct_orders_under_which_it_has_a_cause:
  fixes maker worker :: "'being"
    and process :: "'act"
    and rank :: "'being \<Rightarrow> 'rank"
    and acts :: "'being \<Rightarrow> 'act \<Rightarrow> bool"
  assumes "acts maker process \<and> acts worker process"
    "rank maker \<noteq> rank worker"
  shows "maker \<noteq> worker \<and> (\<exists> a b. rank a \<noteq> rank b \<and> acts a process \<and> acts b process)"
  using assms by metis

lemma giving_a_form_at_the_beginning_and_maintaining_its_power_during_a_later_operation_are_distinct_relations:
  fixes origin exercise :: "'stage"
    and given active conserved :: "'stage \<Rightarrow> bool"
  assumes "given origin"
    "active exercise"
    "\<forall> t. active t \<longrightarrow> conserved t"
    "origin \<noteq> exercise"
  shows "given origin \<and> (\<exists> t. t \<noteq> origin \<and> active t \<and> conserved t)"
  using assms by metis

lemma isaiahs_language_of_works_done_for_the_people_and_the_summas_language_of_work_within_them_need_a_bridge_between_beneficiary_and_agent:
  fixes beneficiary performer :: "'person"
    and workDone :: "'act"
    and forPerson withinPerson :: "'act \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "forPerson workDone beneficiary"
    "withinPerson workDone performer"
    "\<forall> a. withinPerson workDone a \<longrightarrow> a = performer"
    "beneficiary \<noteq> performer"
  shows "(forPerson workDone beneficiary \<and> \<not> withinPerson workDone beneficiary) \<and> withinPerson workDone performer \<and> \<not> (\<forall> e p. forPerson e p \<longrightarrow> withinPerson e p)"
  using assms by blast

lemma a_fire_endowed_with_an_effective_heating_power_refutes_the_exclusive_claim_that_created_natures_do_no_work:
  fixes fire :: "'being"
    and endowed suitable acts idle :: "'being \<Rightarrow> bool"
  assumes "endowed fire"
    "suitable fire"
    "\<forall> a. endowed a \<longrightarrow> suitable a \<longrightarrow> acts a"
    "\<forall> a. idle a \<longrightarrow> \<not> acts a"
  shows "(acts fire \<and> \<not> idle fire) \<and> \<not> (\<forall> a. endowed a \<longrightarrow> \<not> acts a)"
  using assms by blast

lemma the_planned_bed_the_carpenters_application_and_the_instruments_edge_have_distinct_roles_in_one_cut:
  fixes work rest :: "'case"
    and intended sharp applied cut :: "'case \<Rightarrow> bool"
  assumes "intended work \<and> intended rest"
    "sharp work \<and> sharp rest"
    "applied work \<and> \<not> applied rest"
    "\<forall> t. intended t \<longrightarrow> sharp t \<longrightarrow> applied t \<longrightarrow> cut t"
    "\<forall> t. cut t \<longrightarrow> applied t"
  shows "(cut work \<and> \<not> cut rest) \<and> \<not> (\<forall> t. intended t \<longrightarrow> sharp t \<longrightarrow> cut t)"
  using assms by blast

lemma the_end_of_a_created_act_its_dependence_on_the_first_agents_application_and_its_sustained_power_belong_to_one_act:
  fixes first worker :: "'being"
    and deed :: "'act"
    and performs :: "'being \<Rightarrow> 'act \<Rightarrow> bool"
    and grants :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and actsThrough :: "'being \<Rightarrow> 'being \<Rightarrow> 'act \<Rightarrow> bool"
    and seeksGood orderedToFirst :: "'act \<Rightarrow> bool"
  assumes "performs worker deed"
    "grants first worker"
    "\<forall> a b e. grants a b \<longrightarrow> performs b e \<longrightarrow> actsThrough a b e"
    "seeksGood deed"
    "\<forall> e. seeksGood e \<longrightarrow> orderedToFirst e"
  shows "(performs worker deed \<and> actsThrough first worker deed) \<and> orderedToFirst deed"
  using operative_secondary_causality_depends_on_a_sustained_power[where god=first and agent=worker and effect=deed and actsOn=performs and suppliesPower=grants and actsThrough=actsThrough, OF assms(1,2,3)] assms(4,5) by blast

lemma job_can_attribute_the_clothing_of_the_body_to_god_while_the_growth_of_its_parts_has_created_causes:
  fixes god nature :: "'agent"
    and skin bone :: "'part"
    and attributed worksThrough :: "'agent \<Rightarrow> 'part \<Rightarrow> bool"
  assumes "worksThrough nature skin \<and> worksThrough nature bone"
    "\<forall> p. worksThrough nature p \<longrightarrow> attributed god p"
  shows "(attributed god skin \<and> attributed god bone) \<and> \<not> (\<forall> p. attributed god p \<longrightarrow> \<not> worksThrough nature p)"
  using assms by blast

lemma the_sufficiency_of_the_first_agent_can_include_the_secondary_agents_actual_power_to_work:
  fixes effect planned :: "'effect \<Rightarrow> bool"
    and given achieves :: "'agent \<Rightarrow> 'effect \<Rightarrow> bool"
  assumes "\<forall> x. effect x \<longrightarrow> planned x"
    "\<exists> c x. effect x \<and> given c x"
    "\<forall> c x. given c x \<longrightarrow> achieves c x"
  shows "(\<exists> x c. planned x \<and> given c x \<and> achieves c x) \<and> \<not> (\<forall> x c. planned x \<longrightarrow> \<not> achieves c x)"
  using the_created_agents_capacity_for_a_particular_work_can_be_planned_in_the_very_order_it_executes[where isEffect=effect and inPlan=planned and granted=given and achieves=achieves, OF assms] .

lemma a_uniqueness_rule_within_one_rank_of_agents_does_not_compete_with_the_attribution_of_one_act_across_two_ranks:
  fixes first secondary :: "'being"
    and oneAct :: "'act"
    and role :: "'being \<Rightarrow> 'role"
    and causes :: "'being \<Rightarrow> 'act \<Rightarrow> bool"
  assumes "causes first oneAct \<and> causes secondary oneAct"
    "first \<noteq> secondary"
    "\<forall> a b e. role a = role b \<longrightarrow> causes a e \<longrightarrow> causes b e \<longrightarrow> a = b"
  shows "role first \<noteq> role secondary \<and> (\<exists> e. causes first e \<and> causes secondary e)"
  using assms by blast

lemma the_gift_of_a_form_leaves_further_explanatory_roles_for_conservation_application_and_end:
  fixes first later :: "'stage"
    and granted sustained applied finalCause :: "'stage \<Rightarrow> bool"
  assumes "granted first"
    "sustained later \<and> applied later \<and> finalCause later"
    "first \<noteq> later"
  shows "granted first \<and> (\<exists> t. t \<noteq> first \<and> sustained t \<and> applied t \<and> finalCause t)"
  using assms by metis

end
