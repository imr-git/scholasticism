theory Aquinas_SensoryMaturityTheFleeingLambAndTheFledglingsLesson
  imports Aquinas_TheFirstTeachersLearningChildrenAndTheKnowledgeDueAtAnAge
begin

lemma removing_a_corruptible_bodys_burden_does_not_remove_a_distinct_limit_from_the_age_of_the_organ:
  fixes infancy :: "'stage"
    and burdens immature full :: "'stage \<Rightarrow> bool"
  assumes "\<not> burdens infancy"
    "immature infancy"
    "\<forall> s. immature s \<longrightarrow> \<not> full s"
  shows "(\<not> burdens infancy \<and> \<not> full infancy) \<and> \<not> (\<forall> s. \<not> burdens s \<longrightarrow> full s)"
  using assms by blast

lemma a_lambs_immediate_avoidance_of_a_wolf_measures_one_operation_and_cannot_set_the_timetable_for_full_human_judgment:
  fixes lamb child :: "'creature"
    and small responds :: "'creature \<Rightarrow> bool"
    and rank :: "'creature \<Rightarrow> nat"
  assumes "small lamb"
    "responds lamb"
    "rank lamb < rank child"
    "\<not> responds child"
  shows "(responds lamb \<and> \<not> responds child) \<and> \<not> (\<forall> x y. rank x < rank y \<longrightarrow> responds x \<longrightarrow> responds y)"
  using smallness_can_coexist_with_immediate_walking_in_some_animals_while_a_higher_rank_does_not_preserve_that_timetable[where young=lamb and higher=child and small=small and walks=responds and rank=rank, OF assms] assms(2,4) by blast

lemma a_strict_increase_in_the_exercise_of_a_power_precludes_its_having_already_attained_the_same_measure_at_birth:
  fixes first mature :: "nat"
  assumes "0 < first"
    "first < mature"
  shows "0 < first \<and> first \<noteq> mature \<and> \<not> (mature \<le> first)"
  using assms by arith

lemma an_organic_obstacle_to_the_operation_of_inner_sense_can_prevent_adult_rational_performance_while_leaving_age_appropriate_activity:
  fixes early :: "'stage"
    and organReady innerReady full activity :: "'stage \<Rightarrow> bool"
  assumes "\<not> organReady early"
    "\<forall> s. innerReady s \<longrightarrow> organReady s"
    "\<forall> s. full s \<longrightarrow> innerReady s"
    "activity early"
  shows "(activity early \<and> \<not> full early) \<and> \<not> (\<forall> s. activity s \<longrightarrow> full s)"
  using immature_sensory_operations_limit_the_exercise_of_reason[where child=early and matureInnerSense=innerReady and completeUseOfReason=full] assms by blast

lemma the_suspension_of_sense_in_sleep_and_development_of_the_senses_in_childhood_block_full_judgment_by_distinct_conditions:
  fixes sleep infant :: "'stage"
    and judges compares access mature :: "'stage \<Rightarrow> bool"
  assumes "\<forall> s. judges s \<longrightarrow> compares s"
    "\<forall> s. compares s \<longrightarrow> access s"
    "\<not> access sleep"
    "access infant"
    "\<not> mature infant"
    "\<forall> s. judges s \<longrightarrow> mature s"
  shows "(\<not> judges sleep \<and> \<not> judges infant) \<and> sleep \<noteq> infant \<and> \<not> (\<forall> s. \<not> judges s \<longrightarrow> \<not> access s)"
  using suspension_of_sense_limits_complete_judgment[where dreamer=sleep and perfectJudgment=judges and comparesToThings=compares and sensoryAccess=access, OF assms(1,2,3)] assms(3,4,5,6) by blast

lemma a_burden_of_corruption_can_restrict_an_operation_already_due_at_ones_age_while_immaturity_concerns_an_operation_not_yet_due:
  fixes present later :: "'act"
    and due intact impaired :: "'act \<Rightarrow> bool"
  assumes "due present \<and> \<not> due later"
    "\<forall> a. due a \<longrightarrow> intact a"
    "\<not> intact later"
    "\<not> impaired present"
  shows "(intact present \<and> \<not> impaired present) \<and> (\<not> due later \<and> \<not> intact later) \<and> present \<noteq> later"
  using assms by blast

lemma a_single_early_response_in_one_animal_is_compatible_with_other_animals_developing_a_further_skill_under_instruction:
  fixes lamb bird :: "'creature"
    and avoidWolf fly :: "'skill"
    and early later :: "'creature \<Rightarrow> 'skill \<Rightarrow> bool"
  assumes "early lamb avoidWolf"
    "\<not> early bird fly \<and> later bird fly"
  shows "(early lamb avoidWolf \<and> later bird fly) \<and> \<not> (\<forall> x a. later x a \<longrightarrow> early x a)"
  using assms by blast

end
