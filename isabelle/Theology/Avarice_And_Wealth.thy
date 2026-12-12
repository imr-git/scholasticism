theory Avarice_And_Wealth
  imports Liberality_And_Use
begin

lemma the_end_limits_the_acquisition_of_instrumental_goods:
  fixes overMeasure proportionateToEnd rightlyOrdered :: "'a \<Rightarrow> bool"
    and acquisition :: "'a"
  assumes "overMeasure acquisition"
    "\<forall> a. overMeasure a \<longrightarrow> \<not> proportionateToEnd a"
    "\<forall> a. rightlyOrdered a \<longrightarrow> proportionateToEnd a"
  shows "\<not> rightlyOrdered acquisition"
  using assms by blast

lemma avarice_in_its_strict_sense_has_a_more_specific_object_than_any_inordinate_desire:
  fixes inordinateDesire seeksWealth strictAvarice :: "'a \<Rightarrow> bool"
    and ambition :: "'a"
  assumes "inordinateDesire ambition"
    "\<not> seeksWealth ambition"
    "\<forall> a. strictAvarice a \<longrightarrow> seeksWealth a"
  shows "\<exists> a. inordinateDesire a \<and> \<not> strictAvarice a"
  using assms by blast

lemma immoderate_attachment_to_wealth_can_occur_without_taking_anothers_property:
  fixes excessiveAttachment opposedToLiberality takesAnotherGood :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "excessiveAttachment desire"
    "\<forall> a. excessiveAttachment a \<longrightarrow> opposedToLiberality a"
    "\<not> takesAnotherGood desire"
  shows "\<exists> a. opposedToLiberality a \<and> \<not> takesAnotherGood a"
  using assms by blast

lemma preference_for_wealth_over_charity_grounds_gravity_in_the_case_of_attachment:
  fixes prefersWealthToCharity willingToWrong grave :: "'a \<Rightarrow> bool"
    and desire :: "'a"
  assumes "prefersWealthToCharity desire"
    "\<forall> a. prefersWealthToCharity a \<longrightarrow> willingToWrong a"
    "\<forall> a. willingToWrong a \<longrightarrow> grave a"
  shows "grave desire"
  using assms by blast

lemma lowliness_of_the_good_desired_does_not_rank_every_sin_by_gravity:
  fixes pursuesLowerGood harmsGreaterGood :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and avarice other :: "'a"
  assumes "pursuesLowerGood avarice other"
    "harmsGreaterGood other avarice"
    "\<forall> a c. harmsGreaterGood a c \<longrightarrow> \<not> harmsGreaterGood c a"
  shows "\<not> (\<forall> a c. pursuesLowerGood a c \<longrightarrow> harmsGreaterGood a c)"
  using assms by blast

lemma delight_in_knowing_oneself_a_possessor_is_intellectual_in_its_term:
  fixes delightsInAwareness terminatesInApprehension spiritualPleasure :: "'a \<Rightarrow> bool"
    and delight :: "'a"
  assumes "delightsInAwareness delight"
    "\<forall> a. delightsInAwareness a \<longrightarrow> terminatesInApprehension a"
    "\<forall> a. terminatesInApprehension a \<longrightarrow> spiritualPleasure a"
  shows "spiritualPleasure delight"
  using assms by blast

lemma the_exchangeability_of_money_makes_it_an_end_for_many_further_choices:
  fixes purchasable desired :: "'g \<Rightarrow> bool"
    and pursuedForWealth :: "'a \<Rightarrow> bool"
    and undertakenFor :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and act :: "'a"
    and good :: "'g"
  assumes "undertakenFor act good"
    "desired good"
    "purchasable good"
    "\<forall> a g. undertakenFor a g \<longrightarrow> desired g \<longrightarrow> purchasable g \<longrightarrow> pursuedForWealth a"
  shows "pursuedForWealth act"
  using assms by blast

lemma retaining_and_acquiring_wealth_can_generate_different_secondary_vices:
  fixes refusesMercy deceivesForGain motivatedByWealth :: "'a \<Rightarrow> bool"
    and refusal deceit :: "'a"
  assumes "refusesMercy refusal"
    "deceivesForGain deceit"
    "\<forall> a. refusesMercy a \<longrightarrow> motivatedByWealth a"
    "\<forall> a. deceivesForGain a \<longrightarrow> motivatedByWealth a"
  shows "motivatedByWealth refusal \<and> motivatedByWealth deceit"
  using assms by blast

end
