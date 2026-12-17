theory Injustice_Its_Matter_And_The_Choice_Of_The_Agent_Disputed
  imports Rendering_A_Due_And_The_Priority_Of_Justice_Disputed Justice_And_Injustice
begin

lemma identifying_all_inequity_with_particular_injustice_would_apply_particular_injustice_to_every_sin_in_first_john:
  fixes sin iniquity particularInjustice :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sin a \<longrightarrow> iniquity a"
    "\<forall> a. iniquity a \<longrightarrow> particularInjustice a"
  shows "\<forall> a. sin a \<longrightarrow> particularInjustice a"
  using assms by blast

lemma opposition_to_every_virtue_would_exclude_a_special_vice_if_each_special_vice_were_confined_to_one_opposition:
  fixes special :: "'v \<Rightarrow> bool"
    and opposes :: "'v \<Rightarrow> 'h \<Rightarrow> bool"
    and injustice :: "'v"
  assumes "\<forall> h. opposes injustice h"
    "\<forall> v. special v \<longrightarrow> (\<exists> h. \<not> opposes v h)"
  shows "\<not> special injustice"
  using assms by blast

lemma the_objection_from_the_will_relies_on_a_common_subject_determining_the_scope_of_a_vice:
  fixes sin involvesWill unjust :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sin a \<longrightarrow> involvesWill a"
    "\<forall> a. involvesWill a \<longrightarrow> unjust a"
  shows "\<forall> a. sin a \<longrightarrow> unjust a"
  using assms by blast

lemma a_vice_opposed_to_a_virtue_in_its_proper_matter_can_be_identified_by_that_same_matter:
  fixes matter :: "'v \<Rightarrow> 'o"
    and opposed :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and justice injustice :: "'v"
    and equitableShare :: "'o"
  assumes "matter justice = equitableShare"
    "opposed injustice justice"
    "\<forall> v w. opposed v w \<longrightarrow> matter v = matter w"
  shows "matter injustice = equitableShare"
  using assms by metis

lemma every_sin_can_be_termed_iniquity_with_respect_to_the_divine_good_without_equating_it_with_a_distributive_inequality:
  fixes sin opposesDivineGood termedIniquity :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. sin a \<longrightarrow> opposesDivineGood a"
    "\<forall> a. opposesDivineGood a \<longrightarrow> termedIniquity a"
  shows "\<forall> a. sin a \<longrightarrow> termedIniquity a"
  using assms by blast

lemma different_virtues_can_concern_one_outward_deed_under_its_external_term_and_its_inward_origin:
  "\<not> (\<forall>a. wrongful_taking a \<longleftrightarrow> acquisitive_desire a)"
proof
  assume agreement: "\<forall>a. wrongful_taking a \<longleftrightarrow> acquisitive_desire a"
  have no_implication: "\<not> (\<forall>a. acquisitive_desire a \<longrightarrow> wrongful_taking a)"
    by (rule acquisitive_desire_and_wrongful_taking_can_each_occur_without_the_other[THEN conjunct1])
  from no_implication agreement show False by blast
qed

lemma the_scope_of_the_will_can_exceed_the_scope_of_particular_justice_whose_object_is_an_external_relation:
  fixes willed interpersonal properMatter :: "'a \<Rightarrow> bool"
    and inward :: "'a"
  assumes "willed inward \<and> \<not> interpersonal inward"
    "\<forall> a. properMatter a \<longrightarrow> interpersonal a"
  shows "\<exists> a. willed a \<and> \<not> properMatter a"
  using assms by blast

lemma classifying_every_outward_inequality_as_an_act_from_a_habit_would_ascribe_injustice_on_material_evidence_alone:
  fixes unequal expressesHabit :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "unequal deed"
    "\<forall> a. unequal a \<longrightarrow> expressesHabit a"
  shows "expressesHabit deed"
  using assms by blast

lemma the_objection_from_aristotle_reaches_the_habit_only_if_every_instance_of_doing_the_unjust_counts_as_an_act_from_choice:
  fixes outwardlyUnjust chosenForItself habitual :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "outwardlyUnjust deed"
    "\<forall> a. outwardlyUnjust a \<longrightarrow> chosenForItself a"
    "\<forall> a. chosenForItself a \<longrightarrow> habitual a"
  shows "habitual deed"
  using assms by blast

lemma the_analogy_with_intemperance_requires_the_same_relation_to_the_moral_object_in_both_cases:
  fixes materiallyUnjust formallyDisordered revealsHabit :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "materiallyUnjust deed"
    "\<forall> a. materiallyUnjust a \<longrightarrow> formallyDisordered a"
    "\<forall> a. formallyDisordered a \<longrightarrow> revealsHabit a"
  shows "revealsHabit deed"
  using assms by blast

lemma aristotles_case_of_doing_an_unjust_thing_without_an_unjust_habit_is_realized_by_an_unintended_unequal_result:
  fixes unequal chosenAsUnjust actsFromUnjustHabit :: "'a \<Rightarrow> bool"
    and errorCase :: "'a"
  assumes "unequal errorCase"
    "\<not> chosenAsUnjust errorCase"
    "\<forall> a. actsFromUnjustHabit a \<longrightarrow> chosenAsUnjust a"
  shows "unequal errorCase \<and> \<not> actsFromUnjustHabit errorCase"
  using assms by (rule an_unintended_unequal_outcome_can_occur_without_a_settled_unjust_choice)

lemma an_incidental_material_object_does_not_supply_the_intended_formal_object_that_specifies_a_habit:
  fixes material intended :: "'a \<Rightarrow> 'o"
    and deed :: "'a"
    and inequality :: "'o"
  assumes "material deed = inequality"
    "intended deed \<noteq> inequality"
  shows "material deed \<noteq> intended deed"
  using assms by metis

lemma finding_injustice_attractive_for_its_own_sake_is_the_mark_of_the_settled_disposition_in_aristotles_example:
  fixes chosenForItself actFromHabit :: "'a \<Rightarrow> bool"
    and outburst :: "'a"
  assumes "\<not> chosenForItself outburst"
    "\<forall> a. actFromHabit a \<longrightarrow> chosenForItself a"
  shows "\<not> actFromHabit outburst"
  using assms by blast

lemma an_external_imbalance_can_be_identified_without_taking_the_agent_itself_as_the_measure_of_temperance:
  fixes outwardInequality accidental meetsCriterionOfTemperance :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "outwardInequality deed \<and> accidental deed"
    "\<forall> a. meetsCriterionOfTemperance a \<longrightarrow> \<not> accidental a"
  shows "outwardInequality deed \<and> \<not> meetsCriterionOfTemperance deed"
  using assms by blast

end
