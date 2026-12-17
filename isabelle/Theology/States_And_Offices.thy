theory States_And_Offices
  imports Precedence_Of_The_Two_Lives
begin

lemma an_act_of_service_does_not_by_itself_fix_the_agents_state:
  fixes serves free heldInServitude :: "'p \<Rightarrow> bool"
    and helper :: "'p"
  assumes "serves helper"
    "free helper"
    "\<forall> p. free p \<longrightarrow> \<not> heldInServitude p"
  shows "\<not> (\<forall> p. serves p \<longrightarrow> heldInServitude p)"
  using assms by blast

lemma the_division_of_tasks_can_supply_a_community_with_work_beyond_any_one_member:
  fixes canPerform :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'p"
    and firstTask secondTask :: "'a"
  assumes "canPerform first firstTask"
    "canPerform second secondTask"
    "\<not> canPerform first secondTask"
  shows "(\<exists> p. canPerform p firstTask) \<and> (\<exists> p. canPerform p secondTask) \<and> \<not> canPerform first secondTask"
  using assms by blast

lemma difference_in_grade_can_persist_within_one_office:
  fixes office :: "'p \<Rightarrow> 'o"
    and grade :: "'p \<Rightarrow> 'g"
    and first second :: "'p"
  assumes "office first = office second"
    "grade first \<noteq> grade second"
  shows "\<not> (\<forall> p q. office p = office q \<longrightarrow> grade p = grade q)"
  using assms by blast

lemma the_beginning_progress_and_completion_of_service_are_distinct_stages:
  fixes entered advancing attained :: "'p \<Rightarrow> bool"
    and learner :: "'p"
  assumes "entered learner"
    "advancing learner"
    "\<not> attained learner"
  shows "\<exists> p. entered p \<and> advancing p \<and> \<not> attained p"
  using assms by blast

end
