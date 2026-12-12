theory Moral_Anger_Effects
  imports Moral_Anger_Causes
begin

lemma imagined_redress_gives_incomplete_delight:
  fixes anticipates delights actualRedress settled :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "anticipates p"
    "\<forall> x. anticipates x \<longrightarrow> delights x"
    "\<not> actualRedress p"
    "\<forall> x. settled x \<longrightarrow> actualRedress x"
  shows "delights p \<and> \<not> settled p"
  using assms by blast

lemma heat_of_anger_in_aquinas_physiology:
  fixes angry pursues vehement bodilyHeat :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "angry p"
    "\<forall> x. angry x \<longrightarrow> pursues x \<and> vehement x"
    "\<forall> x. pursues x \<longrightarrow> vehement x \<longrightarrow> bodilyHeat x"
  shows "bodilyHeat p"
  using assms by blast

lemma anger_can_disturb_judgment_indirectly:
  fixes disturbed sensoryImpediment judgesFreely :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "disturbed p"
    "\<forall> x. disturbed x \<longrightarrow> sensoryImpediment x"
    "\<forall> x. judgesFreely x \<longrightarrow> \<not> sensoryImpediment x"
  shows "\<not> judgesFreely p"
  using assms by blast

lemma two_routes_to_silence:
  fixes restrains inhibited silent :: "'p \<Rightarrow> bool"
    and controlled overwhelmed :: "'p"
  assumes "restrains controlled"
    "inhibited overwhelmed"
    "\<forall> x. restrains x \<longrightarrow> silent x"
    "\<forall> x. inhibited x \<longrightarrow> silent x"
    "\<not> inhibited controlled"
  shows "silent controlled \<and> silent overwhelmed \<and> controlled \<noteq> overwhelmed"
  using assms by metis

end
