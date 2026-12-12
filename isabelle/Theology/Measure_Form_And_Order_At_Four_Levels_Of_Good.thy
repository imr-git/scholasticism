theory Measure_Form_And_Order_At_Four_Levels_Of_Good
  imports Aquinas_Perfection The_Four_Wounds_And_Augustines_Two_Penal_Conditions
begin

lemma a_surviving_natural_good_excludes_the_complete_absence_of_measure_form_and_order_at_the_level_of_that_good:
  fixes nature :: "'g"
    and good mode form order :: "'g \<Rightarrow> bool"
  assumes "good nature"
    "\<forall> g. (\<not> mode g \<and> \<not> form g \<and> \<not> order g) \<longrightarrow> \<not> good g"
  shows "\<not> (\<not> mode nature \<and> \<not> form nature \<and> \<not> order nature)"
  using assms by blast

lemma an_act_cannot_cause_the_very_privation_that_constitutes_it_by_a_strict_priority_to_itself:
  fixes fault privation :: "'e"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "fault = privation"
    "\<forall> e. \<not> causes e e"
  shows "\<not> causes fault privation"
  using assms by blast

lemma different_effects_require_different_faults_only_under_the_extra_assumption_that_each_fault_has_at_most_one_effect:
  fixes act :: "'f"
    and lostMeasure lostForm :: "'e"
    and causes :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "causes act lostMeasure"
    "lostMeasure \<noteq> lostForm"
    "\<forall> f x y. causes f x \<longrightarrow> causes f y \<longrightarrow> x = y"
  shows "\<not> causes act lostForm"
  using assms by blast

lemma the_dependency_of_measure_and_order_on_form_allows_the_three_defects_to_accompany_the_same_loss:
  fixes act :: "'g"
    and measure form order :: "'g \<Rightarrow> bool"
  assumes "\<not> form act"
    "\<forall> g. measure g \<longrightarrow> form g"
    "\<forall> g. order g \<longrightarrow> form g"
  shows "\<not> measure act \<and> \<not> form act \<and> \<not> order act"
  using assms by blast

lemma the_psalmic_analogy_needs_a_correspondence_between_bodily_integrity_and_the_souls_due_order_to_yield_a_triple_privation:
  fixes body soul :: "'s"
    and weakened losesMeasure losesForm losesOrder :: "'s \<Rightarrow> bool"
  assumes "weakened body"
    "weakened body \<longrightarrow> weakened soul"
    "\<forall> s. weakened s \<longrightarrow> losesMeasure s \<and> losesForm s \<and> losesOrder s"
  shows "(losesMeasure body \<and> losesForm body \<and> losesOrder body) \<and> (losesMeasure soul \<and> losesForm soul \<and> losesOrder soul)"
  using assms by blast

lemma measure_form_and_order_can_remain_in_a_created_subject_while_the_due_order_of_its_particular_act_is_absent:
  fixes nature act :: "'g"
    and good complete form measure order :: "'g \<Rightarrow> bool"
  assumes "good nature"
    "\<forall> g. good g \<longrightarrow> complete g"
    "\<forall> g. complete g \<longrightarrow> form g"
    "\<forall> g. form g \<longrightarrow> measure g"
    "\<forall> g. form g \<longrightarrow> order g"
    "\<not> order act"
  shows "(measure nature \<and> form nature \<and> order nature) \<and> \<not> order act \<and> nature \<noteq> act"
proof -
 note r = mode_species_and_order[where good=good and complete=complete and form=form and measure=measure and inclination=order, OF assms(2-5)]
 from r assms(1,6) show ?thesis by blast
qed

end
