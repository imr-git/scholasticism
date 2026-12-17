theory Charity_And_Discord
  imports Charity_And_Envy
begin

lemma disagreement_in_opinion_can_leave_concord_of_wills_intact:
  fixes wills :: "'p \<Rightarrow> 'e"
    and judgesMeans :: "'p \<Rightarrow> 'm"
    and first second :: "'p"
  assumes "wills first = wills second"
    "judgesMeans first \<noteq> judgesMeans second"
  shows "\<not> (\<forall> x y. wills x = wills y \<longrightarrow> judgesMeans x = judgesMeans y)"
  using assms by blast

lemma inordinate_private_preference_can_fracture_concord:
  fixes privateFirst refusesCommon agrees :: "'a \<Rightarrow> bool"
    and person :: "'a"
  assumes "privateFirst person"
    "\<forall> x. privateFirst x \<longrightarrow> refusesCommon x"
    "\<forall> x. agrees x \<longrightarrow> \<not> refusesCommon x"
  shows "\<not> agrees person"
  using assms by blast

end
