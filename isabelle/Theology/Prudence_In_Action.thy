theory Prudence_In_Action
  imports Charity_And_Folly
begin

lemma reason_compares_present_evidence_with_what_is_not_yet_present:
  fixes perceived futureContingent considered :: "'e \<Rightarrow> bool"
    and possibleEvent :: "'e"
  assumes "futureContingent possibleEvent"
    "considered possibleEvent"
    "\<forall> e. futureContingent e \<longrightarrow> \<not> perceived e"
  shows "\<exists> e. considered e \<and> \<not> perceived e"
  using assms by blast

lemma deliberation_about_an_action_to_be_done_is_practical:
  fixes feasible :: "'a \<Rightarrow> bool"
    and serves :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and practicalObject :: "'a \<Rightarrow> bool"
    and means :: "'a"
    and endGood :: "'e"
  assumes "feasible means"
    "serves means endGood"
    "\<forall> a e. feasible a \<longrightarrow> serves a e \<longrightarrow> practicalObject a"
  shows "practicalObject means"
  using assms by blast

lemma a_universal_rule_can_be_applied_when_a_particular_case_is_recognized:
  fixes relevant due :: "'c \<Rightarrow> bool"
    and circumstance :: "'c"
  assumes "\<forall> c. relevant c \<longrightarrow> due c"
    "relevant circumstance"
  shows "due circumstance"
  using assms by blast

lemma right_judgment_without_right_appetite_does_not_establish_prudence:
  fixes judgesCorrectly wantsRightEnd prudent :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "judgesCorrectly person"
    "\<not> wantsRightEnd person"
    "\<forall> p. prudent p \<longrightarrow> wantsRightEnd p"
  shows "judgesCorrectly person \<and> \<not> prudent person"
  using assms by blast

lemma different_formal_objects_distinguish_prudence_from_another_intellectual_habit:
  fixes matter :: "'h \<Rightarrow> 'm"
    and aspect :: "'h \<Rightarrow> 'f"
    and prudence contemplation :: "'h"
  assumes "matter prudence = matter contemplation"
    "aspect prudence \<noteq> aspect contemplation"
  shows "matter prudence = matter contemplation \<and> prudence \<noteq> contemplation"
  using assms by metis

lemma application_of_a_fixed_end_leaves_open_different_possible_means:
  fixes endOf :: "'a \<Rightarrow> 'e"
    and first second :: "'a"
  assumes "first \<noteq> second"
    "endOf first = endOf second"
  shows "\<not> (\<forall> a b. endOf a = endOf b \<longrightarrow> a = b)"
  using assms by blast

lemma the_mean_in_a_particular_action_can_be_found_by_reasoning_about_means:
  fixes fits reachesMean :: "'a \<Rightarrow> 'c \<Rightarrow> bool"
    and first second :: "'a"
    and circumstances :: "'c"
  assumes "fits first circumstances"
    "\<not> fits second circumstances"
    "\<forall> a c. reachesMean a c \<longleftrightarrow> fits a c"
  shows "reachesMean first circumstances \<and> \<not> reachesMean second circumstances"
  using assms by blast

record prudential_process =
  prudential_counselled :: bool
  prudential_judged :: bool
  prudential_commanded :: bool

definition practical_application :: "prudential_process \<Rightarrow> bool" where
  "practical_application p \<longleftrightarrow> prudential_counselled p \<and>
    prudential_judged p \<and> prudential_commanded p"

lemma sound_deliberation_and_judgment_can_stop_before_command:
  "\<exists>p. prudential_counselled p \<and> prudential_judged p \<and> \<not> practical_application p"
proof
  show "prudential_counselled \<lparr>prudential_counselled = True, prudential_judged = True, prudential_commanded = False\<rparr> \<and>
    prudential_judged \<lparr>prudential_counselled = True, prudential_judged = True, prudential_commanded = False\<rparr> \<and>
    \<not> practical_application \<lparr>prudential_counselled = True, prudential_judged = True, prudential_commanded = False\<rparr>"
    by (simp add: practical_application_def)
qed

lemma careful_deliberation_is_compatible_with_prompt_execution:
  fixes deliberateInquiry promptExecution :: "'a \<Rightarrow> bool"
    and action :: "'a"
  assumes "deliberateInquiry action"
    "promptExecution action"
  shows "\<not> (\<forall> a. deliberateInquiry a \<longrightarrow> \<not> promptExecution a)"
  using assms by blast

lemma practical_reason_can_choose_means_for_a_common_good:
  fixes commonGood :: "'e \<Rightarrow> bool"
    and consideredMeans :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and policy :: "'a"
    and peace :: "'e"
  assumes "commonGood peace"
    "consideredMeans policy peace"
  shows "\<exists> e. commonGood e \<and> (\<exists> a. consideredMeans a e)"
  using assms by blast

lemma different_communities_can_specify_different_kinds_of_prudence:
  fixes endOf :: "'h \<Rightarrow> 'e"
    and household civic :: "'h"
    and householdGood cityGood :: "'e"
  assumes "endOf household = householdGood"
    "endOf civic = cityGood"
    "householdGood \<noteq> cityGood"
  shows "household \<noteq> civic"
  using assms by metis

lemma being_governed_does_not_remove_an_agents_own_practical_judgment:
  fixes governed exercisesJudgment :: "'p \<Rightarrow> bool"
    and citizen :: "'p"
  assumes "governed citizen"
    "exercisesJudgment citizen"
  shows "\<not> (\<forall> p. governed p \<longrightarrow> \<not> exercisesJudgment p)"
  using assms by blast

lemma skill_in_choosing_means_to_a_bad_end_is_not_complete_prudence:
  fixes suitedTo :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and goodEnd :: "'g \<Rightarrow> bool"
    and trulyPrudentAt :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and means :: "'a"
    and endInView :: "'g"
  assumes "suitedTo means endInView"
    "\<not> goodEnd endInView"
    "\<forall> a g. trulyPrudentAt a g \<longrightarrow> goodEnd g"
  shows "suitedTo means endInView \<and> \<not> trulyPrudentAt means endInView"
  using assms by blast

lemma grace_and_the_connection_of_virtues_yield_prudence:
  fixes inGrace inCharity :: "'p \<Rightarrow> bool"
    and infusedVirtue :: "'v \<Rightarrow> bool"
    and possesses :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
    and person :: "'p"
    and prudence :: "'v"
  assumes "inGrace person"
    "\<forall> p. inGrace p \<longrightarrow> inCharity p"
    "\<forall> p v. inCharity p \<longrightarrow> infusedVirtue v \<longrightarrow> possesses p v"
    "infusedVirtue prudence"
  shows "possesses person prudence"
  using assms by blast

lemma natural_knowledge_of_an_end_leaves_particular_means_to_be_learned:
  fixes knowsPrinciples experienced maturePrudence :: "'p \<Rightarrow> bool"
    and learner :: "'p"
  assumes "knowsPrinciples learner"
    "\<not> experienced learner"
    "\<forall> p. maturePrudence p \<longrightarrow> experienced p"
  shows "knowsPrinciples learner \<and> \<not> maturePrudence learner"
  using assms by blast

lemma forgetting_a_necessary_fact_can_impede_a_particular_command:
  fixes recalls :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and effectivelyCommands :: "'p \<Rightarrow> bool"
    and agent :: "'p"
    and fact :: "'f"
  assumes "\<not> recalls agent fact"
    "\<forall> p. effectivelyCommands p \<longrightarrow> recalls p fact"
  shows "\<not> effectivelyCommands agent"
  using assms by blast

end
