theory Philosophy_In_Poverty_And_The_End_Of_Prudence
  imports Moral_Virtue_Comparisons
begin

lemma the_preference_of_philosophy_and_the_need_for_resources_can_run_in_opposite_directions:
  "\<exists>(worth :: bool \<Rightarrow> nat) (relief :: bool \<Rightarrow> nat). worth False < worth True \<and> relief True < relief False"
  by (rule exI[where x="\<lambda>philosophy. if philosophy then (2::nat) else 1"],
    rule exI[where x="\<lambda>philosophy. if philosophy then (1::nat) else 2"], simp)

lemma the_object_of_reason_and_the_motion_of_appetite_support_two_orderings:
  fixes universal particulars moves :: "'h \<Rightarrow> bool" and higher mobilises nobler applies :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
  assumes "universal intellectual" "particulars moral" "moves moral"
    "\<And>x y. universal x \<Longrightarrow> particulars y \<Longrightarrow> higher x y"
    "\<And>x y. moves x \<Longrightarrow> universal y \<Longrightarrow> mobilises x y"
    "\<And>x y. higher x y \<Longrightarrow> nobler x y" "\<And>x y. mobilises x y \<Longrightarrow> applies x y"
  shows "nobler intellectual moral \<and> applies moral intellectual"
proof -
  have high: "higher intellectual moral" using assms(4)[OF assms(1,2)] .
  have motion: "mobilises moral intellectual" using assms(5)[OF assms(3,1)] .
  have species: "\<forall>x y. higher x y \<longrightarrow> nobler x y" using assms(6) by blast
  have exercise: "\<forall>x y. mobilises x y \<longrightarrow> applies x y" using assms(7) by blast
  show ?thesis by (rule dignity_and_motivation_give_different_comparisons[
    where higherObject=higher and movesToUse=mobilises and betterHabit=nobler and betterForAct=applies
    and intellectual=intellectual and moral=moral, OF high motion species exercise])
qed

lemma greater_persistence_of_a_practised_habit_does_not_imply_greater_permanence_of_its_object:
  "\<exists>(persistence :: bool \<Rightarrow> nat) (stability :: bool \<Rightarrow> nat). persistence False < persistence True \<and>
    stability True < stability False \<and>
    \<not> (\<forall>x y. persistence x < persistence y \<longrightarrow> stability x < stability y)"
proof -
  let ?p = "\<lambda>v. if v then (2::nat) else 1"
  let ?s = "\<lambda>v. if v then (1::nat) else 2"
  have counter: "\<not> (\<forall>x y. ?p x < ?p y \<longrightarrow> ?s x < ?s y)"
  proof
    assume uniform: "\<forall>x y. ?p x < ?p y \<longrightarrow> ?s x < ?s y"
    from uniform[rule_format, of False True] show False by simp
  qed
  show ?thesis by (rule exI[where x="?p"], rule exI[where x="?s"], simp add: counter)
qed

lemma the_capacity_for_truth_can_be_present_without_the_good_use_that_qualifies_the_agent:
  fixes science able willing uses goodUse :: "'p \<Rightarrow> bool"
  assumes "science p" "\<And>a. science a \<Longrightarrow> able a" "\<And>a. uses a \<Longrightarrow> willing a" "\<not> willing p"
    "\<And>a. goodUse a \<Longrightarrow> uses a"
  shows "able p \<and> \<not> goodUse p"
proof -
  have cap: "\<forall>a. science a \<longrightarrow> able a" using assms(2) by blast
  have exercise: "\<forall>a. uses a \<longrightarrow> willing a" using assms(3) by blast
  have result: "able p \<and> \<not> uses p"
    using speculative_virtue_supplies_capacity_for_truth[where knows=science and canConsider=able
      and willsToConsider=willing and considering=uses and scholar=p, OF assms(1) cap exercise assms(4)] .
  with assms(5) show ?thesis by blast
qed

lemma the_prudent_standard_of_the_mean_also_specifies_the_end_intended_in_each_matter:
  fixes middle intended :: "'m \<Rightarrow> 'e" and sets :: "'m \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<And>m. sets m (middle m)" "\<And>m. intended m = middle m"
  shows "\<forall>m. sets m (intended m)"
  using assms by simp

lemma a_good_that_begins_beatitude_can_be_valued_as_an_end_in_a_time_of_need:
  fixes begins desiredForItself :: "'g \<Rightarrow> bool" and usefulness :: "'g \<Rightarrow> nat"
  assumes "begins truth" "\<And>g. begins g \<Longrightarrow> desiredForItself g" "usefulness truth < usefulness provision"
  shows "desiredForItself truth \<and> usefulness truth < usefulness provision"
  using assms by blast

end
