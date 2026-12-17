theory The_Leaves_Of_The_Tree_And_The_First_Appearance_Of_Its_Fruit
  imports Moral_Beatitudes The_Purchase_Within_Reach_And_The_Fear_That_Remains
begin

lemma future_enjoyment_of_the_end_leaves_room_for_a_present_aid_to_its_attainment:
  fixes hopes has :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<And>x a. hopes x a \<Longrightarrow> \<not> has x a" "hopes p goal" "has p aid"
  shows "goal \<noteq> aid \<and> (hopes p goal \<and> \<not> hopes p aid) \<and> \<not> (\<forall>a. has p a \<longrightarrow> \<not> hopes p goal)"
proof -
  have endOfAim: "\<not> hopes p aid \<and> \<not> (\<forall>x. has p x \<longrightarrow> hopes p x)"
    by (rule completion_ends_a_movement_toward_its_own_term[where moving=hopes and complete=has and s=p and g=aid], fact, fact)
  show ?thesis using endOfAim assms by blast
qed

lemma outward_prosperity_does_not_remove_the_spiritual_penalty_of_a_divided_will:
  fixes outwardPain inwardPain divided outwardGain inwardGood faithful :: "'p \<Rightarrow> bool"
  assumes "\<not> outwardPain wicked" "divided wicked" "\<And>p. divided p \<Longrightarrow> inwardPain p" "\<not> outwardGain good" "faithful good" "\<And>p. faithful p \<Longrightarrow> inwardGood p"
  shows "(inwardPain wicked \<and> \<not> outwardPain wicked) \<and> (inwardGood good \<and> \<not> outwardGain good) \<and> \<not> (\<forall>p. \<not> outwardPain p \<longrightarrow> \<not> inwardPain p)" using assms by blast

lemma present_filiation_and_future_manifestation_require_different_predicates:
  fixes children manifest sight :: "'s \<Rightarrow> bool"
  assumes "children now" "\<not> manifest now" "manifest future" "\<And>s. manifest s \<Longrightarrow> sight s"
  shows "(children now \<and> \<not> manifest now) \<and> (sight future \<and> now \<noteq> future) \<and> \<not> (\<forall>s. children s \<longrightarrow> manifest s)" using assms by blast

lemma the_instance_of_the_apostles_in_augustine_does_not_postulate_universal_present_completion:
  shows "\<exists>(apostle :: bool \<Rightarrow> bool) begins (transformed :: bool \<Rightarrow> bool). (\<exists>p. apostle p \<and> begins p) \<and> \<not> (\<forall>p. begins p) \<and> (\<forall>p. \<not> transformed p)"
  by (rule exI[where x=id], rule exI[where x=id], rule exI[where x="\<lambda>p. False"], auto)

lemma the_green_tree_and_the_tree_bearing_young_fruit_supply_different_grounds_for_hope:
  shows "\<exists>(green :: nat \<Rightarrow> bool) (young :: nat \<Rightarrow> bool) (ripe :: nat \<Rightarrow> bool) (grounds :: nat \<Rightarrow> bool). (green 1 \<and> grounds 1 \<and> \<not> young 1) \<and> (young 2 \<and> grounds 2 \<and> \<not> ripe 2) \<and> ripe 3 \<and> \<not> (\<forall>s. grounds s \<longrightarrow> young s) \<and> \<not> (\<forall>s. young s \<longrightarrow> ripe s)"
proof -
  have early: "\<not> (\<forall>s::nat. 1 \<le> s \<longrightarrow> 2 \<le> s)" by (intro notI, drule spec[where x=1], simp)
  have late: "\<not> (\<forall>s::nat. 2 \<le> s \<longrightarrow> 3 \<le> s)" by (intro notI, drule spec[where x=2], simp)
  show ?thesis
    by (rule exI[where x="\<lambda>s::nat. 1 \<le> s"], rule exI[where x="\<lambda>s::nat. 2 \<le> s"], rule exI[where x="\<lambda>s::nat. 3 \<le> s"], rule exI[where x="\<lambda>s::nat. 1 \<le> s"], simp only: early late, simp)
qed

lemma one_promised_reward_can_belong_to_both_lives_under_different_degrees:
  fixes begins complete :: "'r \<Rightarrow> 's \<Rightarrow> bool"
  assumes first: "begins r now \<and> \<not> complete r now" and last: "complete r future"
  shows "(begins r now \<and> complete r future) \<and> now \<noteq> future \<and> \<not> (\<forall>x. begins x now \<longrightarrow> complete x now)"
  using a_reward_can_begin_before_its_completion[where begins=begins and complete=complete and present=now and future=future and reward=r] first last by blast

lemma marks_hundredfold_in_the_present_age_does_not_promise_freedom_from_persecution:
  fixes receives suffers :: "'p \<Rightarrow> bool"
  assumes "receives disciple" "suffers disciple"
  shows "(\<exists>p. receives p \<and> suffers p) \<and> \<not> (\<forall>p. receives p \<longrightarrow> \<not> suffers p)" using assms by blast

lemma consolation_in_both_lives_excludes_an_exclusive_partition_in_chrysostom:
  fixes present future :: "'r \<Rightarrow> bool"
  assumes "present consolation" "future consolation"
  shows "\<not> (\<forall>r. present r \<longrightarrow> \<not> future r) \<and> \<not> (\<forall>r. future r \<longrightarrow> \<not> present r)" using assms by blast

end
