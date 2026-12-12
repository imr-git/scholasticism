theory Aquinas_TertiaRestorationAndParts
  imports Aquinas_TertiaRemission
begin

definition meritCanBearFruit :: "('e \<Rightarrow> bool) \<Rightarrow> ('e \<Rightarrow> bool) \<Rightarrow> 'e \<Rightarrow> bool" where
  "meritCanBearFruit formerlyInCharity presentObstacle work = (formerlyInCharity work \<and> \<not> presentObstacle work)"

lemma the_common_root_of_infused_virtues_explains_why_they_are_restored_together:
  fixes person :: "'e"
    and restoredByPenance grace :: "'e \<Rightarrow> bool"
    and infusedVirtue :: "'f \<Rightarrow> bool"
    and possesses :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "restoredByPenance person"
      "(\<forall> x. restoredByPenance x \<longrightarrow> grace x)"
      "(\<forall> x v. grace x \<longrightarrow> infusedVirtue v \<longrightarrow> possesses x v)"
  shows "(\<forall> v. infusedVirtue v \<longrightarrow> possesses person v)"
  using assms by blast

lemma the_degree_of_restored_grace_need_not_be_the_former_degree:
  fixes oldDegree newDegree :: "nat"
  assumes "oldDegree < newDegree"
  shows "newDegree \<noteq> oldDegree"
  using assms by auto

lemma recovered_filial_dignity_is_compatible_with_the_permanent_loss_of_never_having_fallen:
  fixes penitent :: "'e"
    and reconciled countedAsChild previouslyFell neverFell :: "'e \<Rightarrow> bool"
  assumes "reconciled penitent"
      "(\<forall> x. reconciled x \<longrightarrow> countedAsChild x)"
      "previouslyFell penitent"
      "(\<forall> x. neverFell x \<longrightarrow> \<not> previouslyFell x)"
  shows "countedAsChild penitent \<and> \<not> neverFell penitent"
  using assms by blast

lemma a_subsequent_obstacle_can_suspend_the_fruit_of_a_previously_meritorious_act:
  fixes work :: "'e"
    and formerlyInCharity presentObstacle :: "'e \<Rightarrow> bool"
  assumes "formerlyInCharity work"
      "presentObstacle work"
  shows "formerlyInCharity work \<and> \<not> meritCanBearFruit formerlyInCharity presentObstacle work"
  using assms unfolding meritCanBearFruit_def by auto

lemma removing_the_obstacle_restores_an_originally_meritorious_works_capacity_for_its_end:
  fixes work :: "'e"
    and formerlyInCharity earlierObstacle laterObstacle :: "'e \<Rightarrow> bool"
  assumes "formerlyInCharity work"
      "earlierObstacle work"
      "\<not> laterObstacle work"
  shows "\<not> meritCanBearFruit formerlyInCharity earlierObstacle work \<and> meritCanBearFruit formerlyInCharity laterObstacle work"
  using assms unfolding meritCanBearFruit_def by auto

lemma a_work_lacking_charity_at_its_origin_does_not_acquire_that_origin_from_a_later_conversion:
  fixes work :: "'e"
    and formerlyInCharity presentObstacle :: "'e \<Rightarrow> bool"
  assumes "\<not> formerlyInCharity work"
      "\<not> presentObstacle work"
  shows "\<not> presentObstacle work \<and> \<not> meritCanBearFruit formerlyInCharity presentObstacle work"
  using assms unfolding meritCanBearFruit_def by auto

lemma several_actions_on_the_side_of_the_penitent_can_make_up_the_matter_of_one_sacrament:
  fixes contrition confession :: "'e"
    and neededForIntegralMatter :: "'e \<Rightarrow> bool"
  assumes "neededForIntegralMatter contrition"
      "neededForIntegralMatter confession"
      "contrition \<noteq> confession"
  shows "(\<exists> x y. neededForIntegralMatter x \<and> neededForIntegralMatter y \<and> x \<noteq> y)"
  using assms by blast

lemma reconciliation_joins_the_will_to_repair_submission_to_judgment_and_the_execution_of_repair:
  fixes contrition confession satisfaction :: "'e"
    and purposesReparation submitsToJudgment carriesOutDetermination :: "'e \<Rightarrow> bool"
  assumes "purposesReparation contrition"
      "submitsToJudgment confession"
      "carriesOutDetermination satisfaction"
  shows "(\<exists> x y z. purposesReparation x \<and> submitsToJudgment y \<and> carriesOutDetermination z)"
  using assms by blast

lemma no_single_integral_part_satisfies_the_conjunction_required_of_complete_penance:
  fixes contritionAlone :: "'e"
    and hasContrition hasConfession hasSatisfaction :: "'e \<Rightarrow> bool"
  assumes "hasContrition contritionAlone"
      "\<not> hasConfession contritionAlone"
  shows "hasContrition contritionAlone \<and> \<not> (hasContrition contritionAlone \<and> hasConfession contritionAlone \<and> hasSatisfaction contritionAlone)"
  using assms by blast

lemma different_ends_can_distinguish_the_kinds_of_penitential_change:
  fixes beforeBaptism afterMortalFault :: "'e"
    and intendedChange :: "'e \<Rightarrow> 'f"
    and newLife repairedLife :: "'f"
  assumes "intendedChange beforeBaptism = newLife"
      "intendedChange afterMortalFault = repairedLife"
      "newLife \<noteq> repairedLife"
  shows "beforeBaptism \<noteq> afterMortalFault"
  using assms by metis

end
