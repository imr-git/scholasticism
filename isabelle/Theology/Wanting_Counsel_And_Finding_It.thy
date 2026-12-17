theory Wanting_Counsel_And_Finding_It
  imports Moral_Fear_Effects Moral_Hope
begin

lemma severe_fear_can_prompt_a_search_for_counsel_which_the_agent_cannot_complete:
  fixes fear grave seeks magnifies sound finds :: "'p \<Rightarrow> bool"
  assumes afraid: "fear p" and size: "\<forall>x. fear x \<longrightarrow> grave x" and consult: "\<forall>x. grave x \<longrightarrow> seeks x"
    and bias: "magnifies p" and distortion: "\<forall>x. magnifies x \<longrightarrow> \<not> sound x" and success: "\<forall>x. finds x \<longrightarrow> sound x"
  shows "(seeks p \<and> \<not> finds p) \<and> \<not> (\<forall>x. seeks x \<longrightarrow> finds x)"
proof -
  have split: "seeks p \<and> \<not> sound p"
    by (rule seeking_counsel_and_judging_well[OF afraid size consult bias distortion])
  show ?thesis using split success by blast
qed

lemma two_disturbances_can_each_impede_deliberation_without_being_coextensive:
  shows "\<exists>scatters displaces hinders :: bool \<Rightarrow> bool.
    (\<forall>x. scatters x \<longrightarrow> hinders x) \<and> (\<forall>x. displaces x \<longrightarrow> hinders x) \<and>
    (\<exists>x. scatters x \<and> \<not> displaces x) \<and> (\<exists>x. displaces x \<and> \<not> scatters x)"
  apply (rule exI[of _ "\<lambda>b :: bool. b"])
  apply (rule exI[of _ "\<lambda>b :: bool. \<not> b"])
  apply (rule exI[of _ "\<lambda>b :: bool. True"])
  by auto

lemma care_arising_from_fear_can_reverse_the_bad_ranking_due_to_an_exaggerated_estimate:
  fixes safer other exaggeration :: nat
  assumes choice: "safer < other" and bias: "other < safer + exaggeration"
  shows "let estimate = (\<lambda>advised. if advised then safer else safer + exaggeration)
    in other < estimate False \<and> estimate True < other \<and> estimate True < estimate False"
  using choice bias by (simp add: Let_def; arith)

lemma hope_and_fear_can_both_prompt_consultation_while_a_despaired_of_end_is_excluded:
  fixes hoped difficult possible attends persists seeks urgent :: "'e \<Rightarrow> bool"
  assumes hope: "hoped good" and object: "\<forall>x. hoped x \<longrightarrow> difficult x \<and> possible x"
    and attention: "\<forall>x. difficult x \<longrightarrow> attends x" and persevere: "\<forall>x. possible x \<longrightarrow> persists x"
    and doubt: "\<forall>x. attends x \<longrightarrow> persists x \<longrightarrow> seeks x" and alarm: "urgent danger"
    and pressure: "\<forall>x. urgent x \<longrightarrow> seeks x" and despair: "\<not> possible lost" and openMeans: "\<forall>x. seeks x \<longrightarrow> possible x"
  shows "(seeks good \<and> possible good) \<and> (seeks danger \<and> possible danger) \<and> \<not> seeks lost"
proof -
  have care: "attends good \<and> persists good"
    by (rule hope_supports_attentive_effort[OF object attention persevere hope])
  show ?thesis using care doubt alarm pressure despair openMeans by blast
qed

lemma the_need_for_fresh_counsel_after_failure_leaves_the_success_of_a_new_course_open:
  shows "\<exists>chosen effective :: bool \<Rightarrow> bool \<Rightarrow> bool.
    (\<forall>history. chosen history False \<and> \<not> effective history False \<and> chosen history True) \<and>
    effective True True \<and> \<not> effective False True"
  apply (rule exI[of _ "\<lambda>h :: bool. \<lambda>p :: bool. True"])
  apply (rule exI[of _ "\<lambda>h :: bool. \<lambda>p :: bool. h \<and> p"])
  by auto
end
