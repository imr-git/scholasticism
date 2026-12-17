theory The_Chaff_In_The_Wind_And_The_Work_Of_Patience
  imports Moral_Cardinal_Virtues Prudence_In_Action Patience_And_Sorrow
begin

lemma greatness_in_two_virtuous_exercises_does_not_identify_their_principal_matters:
  fixes great :: "'a \<Rightarrow> bool" and matter :: "'a \<Rightarrow> 'm"
  assumes first: "great generous" and second: "great brave" and different: "matter generous \<noteq> matter brave"
  shows "great generous \<and> great brave \<and> \<not> (\<forall>x y. great x \<longrightarrow> great y \<longrightarrow> matter x = matter y)" using assms by blast

lemma one_condition_for_keeping_good_works_stable_can_support_two_distinct_fields_of_virtue:
  fixes retained humble :: "'a \<Rightarrow> bool" and matter :: "'a \<Rightarrow> 'm"
  assumes guards: "\<forall>a. retained a \<longrightarrow> humble a" and a: "retained first" and b: "retained second" and contrast: "matter first \<noteq> matter second"
  shows "(humble first \<and> humble second) \<and> \<not> (\<forall>x y. humble x \<longrightarrow> humble y \<longrightarrow> matter x = matter y)" using assms by blast

lemma the_perfecting_work_of_patience_can_accompany_the_direct_priority_of_justice:
  fixes establishes protects completes :: "'v \<Rightarrow> bool" and prior :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes constitutes: "establishes justice" and preserves: "protects patience" and perfects: "completes patience"
    and comparison: "\<forall>v w. establishes v \<longrightarrow> protects w \<longrightarrow> prior v w"
  shows "completes patience \<and> prior justice patience \<and> \<not> (\<forall>w. completes w \<longrightarrow> \<not> prior justice w)"
proof -
  have priority: "prior justice patience" by (rule a_virtue_constituting_good_uses_a_more_direct_route_than_removing_an_obstacle[where producesRightOrder=establishes and protectsRightOrder=protects and priorInOrder=prior and justice=justice and patience=patience, OF constitutes preserves comparison])
  show ?thesis using priority perfects by blast
qed

lemma counsel_and_judgment_under_the_broad_heading_of_prudence_do_not_suffice_for_its_principal_act:
  "\<not> (\<forall>p. prudential_counselled p \<longrightarrow> prudential_judged p \<longrightarrow> practical_application p)"
  using sound_deliberation_and_judgment_can_stop_before_command by blast

lemma firmness_outside_mortal_danger_keeps_the_broad_and_special_senses_of_courage_apart:
  fixes danger firm difficult exampleOfFirmness :: "'a \<Rightarrow> bool"
  assumes risk: "danger trial" and steadfast: "firm trial" and serious: "\<forall>x. danger x \<longrightarrow> difficult x"
    and criterion: "\<forall>x. difficult x \<longrightarrow> firm x \<longrightarrow> exampleOfFirmness x" and ordinary: "exampleOfFirmness daily \<and> \<not> danger daily"
  shows "(danger trial \<and> exampleOfFirmness trial) \<and> \<not> (\<forall>x. exampleOfFirmness x \<longrightarrow> danger x)"
proof -
  have exemplifiesTrial: "exampleOfFirmness trial" by (rule special_case_exemplifies_wider_fortitude[where mortalDanger=danger and firm=firm and difficult=difficult and exemplifies=exampleOfFirmness and a=trial, OF risk steadfast serious criterion])
  show ?thesis using risk exemplifiesTrial ordinary by blast
qed

end
