theory Moral_Penal_Debt
  imports Moral_Stain
begin

lemma a_violated_order_accounts_for_a_corresponding_debt:
  fixes violates incurs :: "'a \<Rightarrow> 'r \<Rightarrow> bool"
    and a :: "'a"
    and reason community divine :: "'r"
  assumes "violates a reason \<and> violates a community \<and> violates a divine"
    "\<forall> x r. violates x r \<longrightarrow> incurs x r"
  shows "incurs a reason \<and> incurs a community \<and> incurs a divine"
  using assms by blast

lemma an_unwanted_effect_can_be_penal_while_the_act_is_chosen:
  fixes chosen :: "'a \<Rightarrow> bool"
    and effectOf :: "'e \<Rightarrow> 'a \<Rightarrow> bool"
    and unwanted penal :: "'e \<Rightarrow> bool"
    and a :: "'a"
    and e :: "'e"
  assumes "chosen a"
    "effectOf e a"
    "unwanted e"
    "\<forall> y x. effectOf y x \<longrightarrow> unwanted y \<longrightarrow> penal y"
  shows "chosen a \<and> penal e"
  using assms by blast

lemma aversion_from_the_last_end_removes_the_internal_principle_of_repair:
  fixes aversion losesCharity internallyReparable enduringDebt :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "aversion a"
    "\<forall> x. aversion x \<longrightarrow> losesCharity x"
    "\<forall> x. losesCharity x \<longrightarrow> \<not> internallyReparable x"
    "\<forall> x. aversion x \<longrightarrow> \<not> internallyReparable x \<longrightarrow> enduringDebt x"
  shows "enduringDebt a"
  using assms by blast

lemma loss_and_positive_penalty_follow_different_aspects:
  fixes turnsFromGod seeksFinite losesInfinite finitePositivePenalty :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "turnsFromGod a \<and> seeksFinite a"
    "\<forall> x. turnsFromGod x \<longrightarrow> losesInfinite x"
    "\<forall> x. seeksFinite x \<longrightarrow> finitePositivePenalty x"
  shows "losesInfinite a \<and> finitePositivePenalty a"
  using assms by blast

lemma a_disorder_preserving_the_end_has_no_eternal_debt:
  fixes retainsEnd aversion eternalDebt :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "retainsEnd a"
    "\<forall> x. retainsEnd x \<longrightarrow> \<not> aversion x"
    "\<forall> x. eternalDebt x \<longrightarrow> aversion x"
  shows "\<not> eternalDebt a"
  using assms by blast

lemma forgiveness_can_leave_a_debt_of_satisfaction:
  fixes reconciled guilt restitutionDue satisfaction :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "reconciled a"
    "\<forall> x. reconciled x \<longrightarrow> \<not> guilt x"
    "restitutionDue a"
    "\<forall> x. restitutionDue x \<longrightarrow> satisfaction x"
  shows "\<not> guilt a \<and> satisfaction a"
  using assms by blast

lemma a_medicinal_trial_does_not_infer_a_personal_fault:
  fixes burdensome forGrowth personalRetribution medicinal :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "burdensome a \<and> forGrowth a"
    "\<not> personalRetribution a"
    "\<forall> x. burdensome x \<longrightarrow> forGrowth x \<longrightarrow> medicinal x"
  shows "medicinal a \<and> \<not> personalRetribution a"
  using assms by blast

lemma spiritual_loss_as_punishment_requires_personal_fault:
  fixes personallyGuilty spiritualPenalty bearsSatisfaction :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "bearsSatisfaction a"
    "\<not> personallyGuilty a"
    "\<forall> x. spiritualPenalty x \<longrightarrow> personallyGuilty x"
  shows "bearsSatisfaction a \<and> \<not> spiritualPenalty a"
  using assms by blast

end
