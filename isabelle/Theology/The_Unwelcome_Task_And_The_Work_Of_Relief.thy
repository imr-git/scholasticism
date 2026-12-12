theory The_Unwelcome_Task_And_The_Work_Of_Relief
  imports Moral_Sorrow_Effects Moral_Delight_Effects The_Burden_And_The_Hope_Of_Forgiveness
begin

lemma grief_at_the_work_itself_can_reduce_its_performance_through_the_will:
  fixes application ordinary :: "'a \<Rightarrow> nat" and performance :: "nat \<Rightarrow> nat"
  assumes "disliked task" "\<And>a. disliked a \<Longrightarrow> application a < ordinary a" "\<And>m n. m < n \<Longrightarrow> performance m < performance n"
  shows "application task < ordinary task \<and> performance (application task) < performance (ordinary task)"
  using assms by blast

lemma enjoying_the_work_can_sustain_the_care_that_its_performance_requires:
  fixes enjoys attends doesWell interrupted :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes pleasure: "enjoys p act" and care: "\<forall>x a. enjoys x a \<longrightarrow> attends x a"
    and work: "\<forall>x a. attends x a \<longrightarrow> doesWell x a" and inhibition: "\<And>x a. interrupted x a \<Longrightarrow> \<not> doesWell x a"
  shows "(attends p act \<and> doesWell p act) \<and> \<not> interrupted p act"
proof -
  from delight_indirectly_perfects_operation[where enjoys=enjoys and attendsCarefully=attends and performsDiligently=doesWell and p=p and act=act, OF pleasure care work] pleasure care inhibition show ?thesis by blast
qed

lemma one_sorrow_can_impede_its_object_and_strengthen_a_distinct_remedial_act:
  fixes unwelcome aims hopes weakened stronger :: "'a \<Rightarrow> bool"
  assumes sorrow: "unwelcome task" and remedial: "aims remedy" and hope: "hopes remedy"
    and resists: "\<forall>a. unwelcome a \<longrightarrow> weakened a" and response: "\<forall>a. aims a \<longrightarrow> hopes a \<longrightarrow> stronger a"
    and directions: "\<And>a. stronger a \<Longrightarrow> \<not> weakened a"
  shows "(weakened task \<and> stronger remedy) \<and> task \<noteq> remedy \<and> \<not> (\<forall>a. weakened a)"
proof -
  from sorrow_can_spur_a_remedial_action[where unwelcome=unwelcome and aimsAtRelief=aims and hopeful=hopes and weakened=weakened and strengthened=stronger and burden=task and remedy=remedy, OF sorrow remedial hope resists response] directions show ?thesis by blast
qed

lemma the_penitents_care_can_supply_the_diligence_enjoined_on_the_worker:
  fixes regrets lacks hopes cares raised burdened doesWell :: "'p \<Rightarrow> bool"
  assumes fault: "regrets p \<and> lacks p" and hope: "hopes p" and repentance: "\<And>x. regrets x \<Longrightarrow> hopes x \<Longrightarrow> cares x"
    and activity: "\<And>x. cares x \<Longrightarrow> raised x" and weight: "\<And>x. regrets x \<Longrightarrow> lacks x \<Longrightarrow> burdened x"
    and execution: "\<And>x. cares x \<Longrightarrow> doesWell x"
  shows "(burdened p \<and> doesWell p) \<and> \<not> (\<forall>x. burdened x \<longrightarrow> \<not> doesWell x)"
proof -
  from hope_of_remission_can_explain_earnest_action_while_a_penitent_is_burdened[where regretsFault=regrets and lacksReconciliation=lacks and hopesForgiveness=hopes and takesCare=cares and raised=raised and burdened=burdened and p=p, OF fault hope repentance activity weight] execution show ?thesis by blast
qed

lemma increasing_sorrow_can_increase_effort_so_long_as_relief_still_appears_possible:
  fixes pain desire effort :: "'t \<Rightarrow> nat" and hopes pursues :: "'t \<Rightarrow> bool"
  assumes "pain mild < pain sharp" "hopes sharp"
    "\<And>x y. pain x < pain y \<Longrightarrow> hopes y \<Longrightarrow> desire x < desire y"
    "\<And>x y. desire x < desire y \<Longrightarrow> hopes y \<Longrightarrow> effort x < effort y"
    "pain sharp < pain hopeless \<and> \<not> hopes hopeless" "\<And>t. pursues t \<Longrightarrow> hopes t"
  shows "(desire mild < desire sharp \<and> effort mild < effort sharp) \<and> \<not> (\<forall>x y. pain x < pain y \<longrightarrow> pursues y)"
  using assms by blast

lemma a_lament_can_be_fitting_without_making_the_loss_it_expresses_welcome:
  fixes grievedOver performed fits :: "'a \<Rightarrow> bool" and expresses :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "grievedOver loss \<and> \<not> fits loss" "performed lament \<and> expresses lament loss"
    "\<And>a b. expresses a b \<Longrightarrow> grievedOver b \<Longrightarrow> fits a"
  shows "(grievedOver loss \<and> performed lament \<and> fits lament) \<and> \<not> (\<forall>a b. expresses a b \<longrightarrow> fits a \<longrightarrow> fits b)"
  using assms by blast

end
