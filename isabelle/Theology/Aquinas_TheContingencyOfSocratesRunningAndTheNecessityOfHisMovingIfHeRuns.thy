theory Aquinas_TheContingencyOfSocratesRunningAndTheNecessityOfHisMovingIfHeRuns
  imports Aquinas_TheSuccessorOfEveryCountAndTheDifferenceBetweenVisionAndComprehension
begin

lemma reserving_demonstration_and_its_principles_for_what_cannot_be_otherwise_does_not_exclude_practical_intellectual_judgment:
  fixes choice :: "'matter"
    and demonstrable deliberable fixed intellectual :: "'matter \<Rightarrow> bool"
  assumes "\<forall> x. demonstrable x \<longrightarrow> fixed x"
    "deliberable choice \<and> \<not> fixed choice"
    "\<forall> x. deliberable x \<longrightarrow> intellectual x"
  shows "(intellectual choice \<and> \<not> demonstrable choice) \<and> \<not> (\<forall> x. intellectual x \<longrightarrow> fixed x)"
  using assms by blast

lemma a_rule_used_without_a_time_index_can_hold_at_two_times_while_the_event_changes_between_them:
  fixes early late :: "'time"
    and runs moves :: "'time \<Rightarrow> bool"
  assumes "runs early \<and> \<not> runs late"
    "\<forall> t. runs t \<longrightarrow> moves t"
  shows "(moves early \<and> early \<noteq> late) \<and> ((runs early \<longrightarrow> moves early) \<and> (runs late \<longrightarrow> moves late))"
  using assms by blast

lemma the_study_of_deliberate_actions_and_of_generated_bodies_provides_two_kinds_of_intellectual_inquiry_into_contingent_subjects:
  fixes morals natural :: "'field"
    and deed organism :: "'subject"
    and studies :: "'field \<Rightarrow> 'subject \<Rightarrow> bool"
    and science intellectual :: "'field \<Rightarrow> bool"
    and contingent :: "'subject \<Rightarrow> bool"
  assumes "science morals \<and> science natural"
    "studies morals deed \<and> studies natural organism"
    "contingent deed \<and> contingent organism"
    "\<forall> f. science f \<longrightarrow> intellectual f"
  shows "(intellectual morals \<and> intellectual natural) \<and> (\<exists> f x. intellectual f \<and> studies f x \<and> contingent x) \<and> \<not> (\<forall> f x. intellectual f \<longrightarrow> studies f x \<longrightarrow> \<not> contingent x)"
  using assms by blast

lemma every_case_of_running_involves_motion_although_socrates_can_rest_and_can_move_without_running:
  fixes race rest walk :: "'state"
    and runs moves :: "'state \<Rightarrow> bool"
  assumes "runs race"
    "\<not> runs rest"
    "\<forall> s. runs s \<longrightarrow> moves s"
    "moves walk \<and> \<not> runs walk"
  shows "(moves race \<and> \<not> (\<forall> s. runs s)) \<and> (\<forall> s. runs s \<longrightarrow> moves s) \<and> \<not> (\<forall> s. moves s \<longrightarrow> runs s)"
  proof -
  note h = a_contingent_run_can_have_a_necessary_consequence[where running=runs and moving=moves and now=race and thenState=rest, OF assms(1-3)]
  show ?thesis using h assms(3,4) by blast
qed

lemma one_intellectual_inquiry_can_have_a_contingent_subject_and_a_necessary_universal_explanation:
  fixes episode rule :: "'thing"
    and investigated explainedByForm varies necessary :: "'thing \<Rightarrow> bool"
  assumes "investigated episode \<and> investigated rule"
    "varies episode"
    "explainedByForm rule"
    "\<forall> x. explainedByForm x \<longrightarrow> necessary x"
    "\<forall> x. varies x \<longrightarrow> \<not> necessary x"
  shows "(investigated episode \<and> \<not> necessary episode) \<and> (investigated rule \<and> necessary rule) \<and> episode \<noteq> rule"
  using assms by blast

end
