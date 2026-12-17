theory Moral_Change_Of_Law
  imports Moral_Force_Of_Law
begin

lemma altered_circumstances_can_remove_a_laws_fitness:
  fixes fit suitableConditions :: "'t \<Rightarrow> bool"
    and earlier later :: "'t"
  assumes "fit earlier"
    "\<not> suitableConditions later"
    "\<forall> t. fit t \<longrightarrow> suitableConditions t"
  shows "fit earlier \<and> \<not> fit later"
  using assms by blast

lemma some_gain_can_fail_to_offset_loss:
  "\<exists>gain loss :: nat. 0 < gain \<and> \<not> loss \<le> gain"
  by (rule exI[of _ 1], rule exI[of _ 2]) simp

lemma custom_can_show_the_communitys_deliberate_judgment:
  fixes repeated authorized expressesJudgment customaryForce :: "'c \<Rightarrow> bool"
    and practice :: "'c"
  assumes "repeated practice"
    "authorized practice"
    "\<forall> x. repeated x \<longrightarrow> expressesJudgment x"
    "\<forall> x. authorized x \<longrightarrow> expressesJudgment x \<longrightarrow> customaryForce x"
  shows "customaryForce practice"
  using assms by blast

lemma dispensation_requires_stewardship_and_a_fit_case:
  fixes entrusted benefitsCommunity exceptional justifiedDispensation :: "'a \<Rightarrow> bool"
    and caseAtHand :: "'a"
  assumes "entrusted caseAtHand"
    "benefitsCommunity caseAtHand"
    "exceptional caseAtHand"
    "\<forall> x. entrusted x \<longrightarrow> benefitsCommunity x \<longrightarrow> exceptional x \<longrightarrow> justifiedDispensation x"
  shows "justifiedDispensation caseAtHand"
  using assms by blast

end
