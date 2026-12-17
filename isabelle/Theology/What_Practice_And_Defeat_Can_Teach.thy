theory What_Practice_And_Defeat_Can_Teach
  imports Moral_Hope
begin

lemma practice_and_a_disappointing_trial_have_different_effects_in_different_subjects:
  fixes trained failed able estimates hopes :: "'p \<Rightarrow> bool"
  assumes practice: "trained veteran" and skill: "\<forall>p. trained p \<longrightarrow> able p"
    and setback: "failed learner" and correction: "\<forall>p. failed p \<longrightarrow> \<not> estimates p"
    and appraisal: "\<forall>p. hopes p \<longrightarrow> estimates p" and confidence: "hopes veteran"
  shows "(able veteran \<and> estimates veteran) \<and> \<not> hopes learner \<and> veteran \<noteq> learner"
  using experience_changes_hope_in_two_ways[OF practice skill setback correction appraisal] appraisal confidence by blast

lemma training_and_instruction_can_both_open_a_prospect_through_different_changes:
  fixes before after :: nat
  assumes "before < after"
  defines "withinPower \<equiv> (\<lambda>s :: nat \<times> nat. after \<le> fst s)" and "expected \<equiv> (\<lambda>s :: nat \<times> nat. after \<le> snd s)"
  shows "(\<not> withinPower (before,before) \<and> withinPower (after,after)) \<and>
    (withinPower (after,before) \<and> \<not> expected (after,before)) \<and> (withinPower (after,after) \<and> expected (after,after))"
  using assms unfolding withinPower_def expected_def by auto

lemma seeing_how_a_task_is_possible_can_affect_the_appetite_before_the_task_is_executed:
  fixes shown judges arduous hopes executed :: "'g \<Rightarrow> bool"
  assumes "shown task" "arduous task" "\<not> executed task" "\<And>g. shown g \<Longrightarrow> judges g" "\<And>g. arduous g \<Longrightarrow> judges g \<Longrightarrow> hopes g"
  shows "(judges task \<and> hopes task \<and> \<not> executed task) \<and> \<not> (\<forall>g. hopes g \<longrightarrow> executed g)"
  using assms by blast

lemma an_encounter_can_disclose_a_limit_which_was_there_before_the_encounter:
  fixes able expects hopes :: "'t \<Rightarrow> bool" and before after :: "'t"
  assumes "\<not> able before" "\<not> able after" "hopes before" "\<not> expects after" "\<And>t. hopes t \<Longrightarrow> expects t"
  shows "(expects before \<and> \<not> able before) \<and> (\<not> hopes after \<and> \<not> able after) \<and> before \<noteq> after"
  using assms by blast

lemma ignorance_can_remove_a_check_without_being_a_sufficient_cause_of_hope:
  fixes knowsLimit estimates hopes :: "'p \<Rightarrow> bool"
  assumes "\<And>p. knowsLimit p \<Longrightarrow> \<not> estimates p" "\<And>p. hopes p \<Longrightarrow> estimates p"
    "hopes rash" "\<not> knowsLimit indifferent" "\<not> hopes indifferent"
  shows "(hopes rash \<and> \<not> knowsLimit rash) \<and> \<not> (\<forall>p. \<not> knowsLimit p \<longrightarrow> hopes p)"
  using assms by blast

lemma former_victories_can_ground_confidence_without_settling_the_next_result:
  fixes won expects actsBravely :: "'c \<Rightarrow> bool"
  assumes "won former" "expects next" "\<not> won next" "\<not> actsBravely next"
  shows "former \<noteq> next \<and> (expects next \<and> \<not> won next) \<and> \<not> (\<forall>c. expects c \<longrightarrow> actsBravely c)"
  using assms by blast

end
