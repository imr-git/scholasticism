theory Charity_And_Acedia
  imports Charity_And_Hatred
begin

lemma sorrow_can_fail_by_its_object_or_by_disabling_good_action:
  fixes fittingObject blocksGood wellOrdered :: "'s \<Rightarrow> bool"
    and grieving :: "'s"
  assumes "fittingObject grieving"
    "blocksGood grieving"
    "\<forall> s. wellOrdered s \<longrightarrow> \<not> blocksGood s"
  shows "fittingObject grieving \<and> \<not> wellOrdered grieving"
  using assms by blast

lemma sorrow_at_the_divine_good_has_a_distinctive_object:
  fixes saddens :: "'s \<Rightarrow> 'g"
    and acedia discomfort :: "'s"
    and divineGood difficulty :: "'g"
  assumes "saddens acedia = divineGood"
    "saddens discomfort = difficulty"
    "divineGood \<noteq> difficulty"
  shows "acedia \<noteq> discomfort"
  using assms by metis

lemma the_first_movement_of_reluctance_can_lack_consent:
  fixes reluctant consents completedRefusal :: "'a \<Rightarrow> bool"
    and firstMotion :: "'a"
  assumes "reluctant firstMotion"
    "\<not> consents firstMotion"
    "\<forall> a. completedRefusal a \<longrightarrow> consents a"
  shows "reluctant firstMotion \<and> \<not> completedRefusal firstMotion"
  using assms by blast

lemma avoidance_of_an_oppressive_sorrow_can_generate_a_further_fault:
  fixes causesSorrow :: "'v \<Rightarrow> bool"
    and seeksEscapeFrom :: "'a \<Rightarrow> 'v \<Rightarrow> bool"
    and motivates :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and acedia :: "'v"
    and furtherAct :: "'a"
  assumes "causesSorrow acedia"
    "seeksEscapeFrom furtherAct acedia"
    "\<forall> v a. causesSorrow v \<longrightarrow> seeksEscapeFrom a v \<longrightarrow> motivates v a"
  shows "\<exists> a. motivates acedia a"
  using assms by blast

end
