theory Moral_Merit
  imports Moral_Justification
begin

lemma merit_before_god_presupposes_divine_ordination:
  fixes freeWork :: "'a \<Rightarrow> bool"
    and assigned merit :: "'a \<Rightarrow> 'r \<Rightarrow> bool"
    and a :: "'a"
    and r :: "'r"
  assumes "freeWork a"
    "assigned a r"
    "\<forall> x y. freeWork x \<longrightarrow> assigned x y \<longrightarrow> merit x y"
  shows "merit a r"
  using assms by blast

lemma a_merely_natural_act_cannot_merit_eternal_life:
  fixes merelyNatural proportionateToGlory meritsGlory :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "merelyNatural act"
    "\<forall> x. merelyNatural x \<longrightarrow> \<not> proportionateToGlory x"
    "\<forall> x. meritsGlory x \<longrightarrow> proportionateToGlory x"
  shows "\<not> meritsGlory act"
  using assms by (rule natural_acts_alone_do_not_merit_a_supernatural_end)

lemma adoption_supplies_a_title_to_the_inheritance:
  fixes grace adopted heir :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "grace a"
    "\<forall> x. grace x \<longrightarrow> adopted x"
    "\<forall> x. adopted x \<longrightarrow> heir x"
  shows "heir a"
  using assms by blast

lemma charity_orders_acts_of_other_virtues_to_the_merited_end:
  fixes commandedByCharity directedToGlory meritorious :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "commandedByCharity act"
    "\<forall> x. commandedByCharity x \<longrightarrow> directedToGlory x"
    "\<forall> x. commandedByCharity x \<longrightarrow> directedToGlory x \<longrightarrow> meritorious x"
  shows "meritorious act"
  using assms by blast

lemma first_grace_cannot_be_the_reward_of_an_earlier_graced_work:
  fixes first merited hasEarlierGrace :: "'g \<Rightarrow> bool"
    and g :: "'g"
  assumes "first g"
    "\<forall> x. first x \<longrightarrow> \<not> hasEarlierGrace x"
    "\<forall> x. merited x \<longrightarrow> hasEarlierGrace x"
  shows "\<not> merited g"
  using assms by blast

lemma a_friends_intercession_gives_congruity_without_an_enforceable_claim:
  fixes praysAsFriend fitting entitledToOthersFirstGrace hasStrictTitle :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "praysAsFriend a"
    "\<forall> x. praysAsFriend x \<longrightarrow> fitting x"
    "\<not> hasStrictTitle a"
    "\<forall> x. entitledToOthersFirstGrace x \<longrightarrow> hasStrictTitle x"
  shows "fitting a \<and> \<not> entitledToOthersFirstGrace a"
  using assms by blast

lemma a_later_fall_interrupts_the_order_on_which_an_earlier_merit_depended:
  fixes interrupted continuingMotion meritsRestoration :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "interrupted a"
    "\<forall> x. interrupted x \<longrightarrow> \<not> continuingMotion x"
    "\<forall> x. meritsRestoration x \<longrightarrow> continuingMotion x"
  shows "\<not> meritsRestoration a"
  using assms by blast

lemma growth_in_grace_belongs_to_progress_toward_glory:
  fixes progress withinMotion meritable :: "'g \<Rightarrow> bool"
    and growth :: "'g"
  assumes "progress growth"
    "\<forall> x. progress x \<longrightarrow> withinMotion x"
    "\<forall> x. withinMotion x \<longrightarrow> meritable x"
  shows "meritable growth"
  using assms by blast

lemma perseverance_as_preserving_motion_is_a_principle_of_merit:
  fixes sustainingPrinciple terminusOfMerit earned :: "'g \<Rightarrow> bool"
    and perseverance :: "'g"
  assumes "sustainingPrinciple perseverance"
    "\<forall> x. sustainingPrinciple x \<longrightarrow> \<not> terminusOfMerit x"
    "\<forall> x. earned x \<longrightarrow> terminusOfMerit x"
  shows "\<not> earned perseverance"
  using assms by blast

lemma temporal_goods_can_be_rewards_under_a_qualified_end:
  fixes servesParticularEnd qualifiedReward ultimateReward temporal :: "'g \<Rightarrow> bool"
    and g :: "'g"
  assumes "temporal g"
    "servesParticularEnd g"
    "\<forall> x. servesParticularEnd x \<longrightarrow> qualifiedReward x"
    "\<forall> x. temporal x \<longrightarrow> \<not> ultimateReward x"
  shows "qualifiedReward g \<and> \<not> ultimateReward g"
  using assms by blast

end
