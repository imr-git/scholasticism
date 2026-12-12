theory Moral_Sorrow_Effects
  imports Moral_Sorrow_Causes
begin

lemma pain_can_prevent_learning_through_attention:
  fixes absorbed attendsToLesson learns :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "absorbed p"
    "\<forall> x. absorbed x \<longrightarrow> \<not> attendsToLesson x"
    "\<forall> x. learns x \<longrightarrow> attendsToLesson x"
  shows "\<not> learns p"
  using assms by blast

lemma grief_without_hope_can_suppress_response:
  fixes overwhelmed hopes seeksEscape :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "overwhelmed p"
    "\<forall> x. overwhelmed x \<longrightarrow> \<not> hopes x"
    "\<forall> x. seeksEscape x \<longrightarrow> hopes x"
  shows "\<not> seeksEscape p"
  using assms by blast

lemma sorrow_can_spur_a_remedial_action:
  fixes unwelcome aimsAtRelief hopeful weakened strengthened :: "'a \<Rightarrow> bool"
    and burden remedy :: "'a"
  assumes "unwelcome burden"
    "aimsAtRelief remedy"
    "hopeful remedy"
    "\<forall> x. unwelcome x \<longrightarrow> weakened x"
    "\<forall> x. aimsAtRelief x \<longrightarrow> hopeful x \<longrightarrow> strengthened x"
  shows "weakened burden \<and> strengthened remedy"
  using assms by blast

lemma sorrow_and_vital_motion_in_aquinas_physiology:
  fixes sorrow contracts obstructsVital bodilyHarm :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "sorrow a"
    "\<forall> x. sorrow x \<longrightarrow> contracts x"
    "\<forall> x. contracts x \<longrightarrow> obstructsVital x"
    "\<forall> x. obstructsVital x \<longrightarrow> bodilyHarm x"
  shows "bodilyHarm a"
  using assms by blast

end
