theory Aquinas_TheOrderOfTheHouseAndTheOrderOfTheKingdom
  imports Aquinas_TheCarpenterTheInstrumentAndTheOrderOfCauses
begin

lemma the_first_objection_requires_every_departure_from_custom_to_be_against_the_nature_established_by_the_creator:
  fixes graft :: "'event"
    and customary consistent :: "'event \<Rightarrow> bool"
  assumes "\<not> customary graft"
    "consistent graft"
  shows "(consistent graft \<and> \<not> customary graft) \<and> \<not> (\<forall> e. consistent e \<longrightarrow> customary e)"
  using assms by blast

lemma two_orders_established_by_the_same_source_need_not_have_identical_bounds_on_what_it_can_do:
  fixes justice natural :: "'order"
    and source :: "'agent"
    and exception :: "'event"
    and founder :: "'order \<Rightarrow> 'agent"
    and admits :: "'order \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "founder justice = source \<and> founder natural = source"
    "admits justice exception"
    "\<not> admits natural exception"
  shows "founder justice = founder natural \<and> justice \<noteq> natural \<and> \<not> (\<forall> o1 o2 e. founder o1 = founder o2 \<longrightarrow> admits o1 e \<longrightarrow> admits o2 e)"
  using assms by metis

lemma altering_a_settled_plan_would_follow_from_a_new_effect_only_if_the_plan_excluded_it:
  fixes earlier later :: "'plan"
    and event :: "'event"
    and permits :: "'plan \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "\<not> permits earlier event"
    "permits later event"
  shows "earlier \<noteq> later \<and> (\<exists> e. permits later e \<and> \<not> permits earlier e)"
  using assms by metis

lemma one_divine_act_outside_the_usual_course_refutes_the_claim_that_all_such_acts_follow_it:
  fixes work :: "'event"
    and divinelyDone usual :: "'event \<Rightarrow> bool"
  assumes "divinelyDone work \<and> \<not> usual work"
  shows "(\<exists> e. divinelyDone e \<and> \<not> usual e) \<and> \<not> (\<forall> e. divinelyDone e \<longrightarrow> usual e)"
  using assms by blast

lemma a_deed_outside_a_householders_order_can_belong_to_the_city_and_kingdom_without_overturning_either_inclusion:
  fixes civicAct :: "'act"
    and house city kingdom :: "'act \<Rightarrow> bool"
  assumes "\<forall> a. house a \<longrightarrow> city a"
    "\<forall> a. city a \<longrightarrow> kingdom a"
    "city civicAct \<and> \<not> house civicAct"
  shows "(\<forall> a. house a \<longrightarrow> kingdom a) \<and> kingdom civicAct \<and> \<not> (\<forall> a. kingdom a \<longrightarrow> house a)"
  using assms by blast

lemma bypassing_a_usual_secondary_agent_and_producing_an_effect_beyond_every_such_agent_are_two_different_ways_to_exceed_the_instituted_order:
  fixes bypass extraordinary :: "'event"
    and usual direct firstOrder inReach :: "'event \<Rightarrow> bool"
  assumes "\<not> usual bypass \<and> \<not> usual extraordinary"
    "direct bypass \<and> direct extraordinary"
    "\<forall> e. direct e \<longrightarrow> firstOrder e"
    "inReach bypass"
    "\<not> inReach extraordinary"
  shows "(firstOrder bypass \<and> \<not> usual bypass) \<and> (firstOrder extraordinary \<and> \<not> usual extraordinary) \<and> bypass \<noteq> extraordinary"
  using an_effect_can_exceed_the_order_of_secondary_causes[where effect=bypass and withinCustom=usual and producedByFirst=direct and withinDivineOrder=firstOrder] an_effect_can_exceed_the_order_of_secondary_causes[where effect=extraordinary and withinCustom=usual and producedByFirst=direct and withinDivineOrder=firstOrder] assms by metis

lemma departing_from_the_downward_inclination_does_not_make_the_giver_of_an_inclination_an_external_forcing_agent:
  fixes raised tide :: "'event"
    and departs givesInclination forced :: "'event \<Rightarrow> bool"
  assumes "departs raised \<and> departs tide"
    "\<not> givesInclination raised \<and> givesInclination tide"
    "\<forall> e. forced e \<longleftrightarrow> departs e \<and> \<not> givesInclination e"
  shows "(forced raised \<and> \<not> forced tide) \<and> \<not> (\<forall> e. departs e \<longrightarrow> forced e)"
  using assms by blast

lemma a_first_cause_which_is_the_rule_of_justice_can_act_beyond_custom_without_acting_unjustly:
  fixes exception :: "'event"
    and divine just ordinary :: "'event \<Rightarrow> bool"
  assumes "divine exception"
    "\<forall> e. divine e \<longrightarrow> just e"
    "\<not> ordinary exception"
  shows "(just exception \<and> \<not> ordinary exception) \<and> \<not> (\<forall> e. \<not> ordinary e \<longrightarrow> \<not> just e)"
  using assms by blast

lemma a_plan_that_reserved_the_extraordinary_act_from_the_start_can_persist_when_that_act_occurs:
  fixes work :: "'event"
    and initial later usual actual :: "'event \<Rightarrow> bool"
  assumes "initial work"
    "actual work \<and> \<not> usual work"
    "\<forall> e. initial e \<longleftrightarrow> later e"
  shows "initial = later \<and> (later work \<and> actual work \<and> \<not> usual work)"
  using assms by (auto simp: fun_eq_iff)

end
