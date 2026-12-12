theory The_Dog_That_Sees_A_Hare
  imports Moral_Hope One_Intention_And_Several_Goods
begin

lemma approach_to_the_nearer_prey_and_rest_at_the_greater_distance_have_different_grounds:
  fixes distance :: "'g \<Rightarrow> nat"
  assumes near: "distance near \<le> reach" and far: "\<not> distance far \<le> reach"
    and start: "\<And>g. distance g \<le> reach \<Longrightarrow> pursues g" and limit: "\<And>g. appraises g \<Longrightarrow> distance g \<le> reach"
    and sign: "\<forall>g. pursues g \<longrightarrow> appraises g"
  shows "(pursues near \<and> appraises near) \<and> (\<not> appraises far \<and> \<not> pursues far) \<and> near \<noteq> far"
proof -
  have run: "pursues near" using near start by blast
  have remote: "\<not> appraises far" using far limit by blast
  have pair: "appraises near \<and> \<not> pursues far"
    using animal_hope_inferred_from_selective_pursuit[OF run remote sign] .
  show ?thesis using run pair remote by blast
qed

lemma absence_of_pursuit_alone_cannot_establish_an_estimate_of_impossibility:
  shows "\<exists>pursues appraises :: bool \<Rightarrow> bool. (\<forall>g. pursues g \<longrightarrow> appraises g) \<and>
    (\<exists>g. pursues g) \<and> (\<exists>g. \<not> pursues g \<and> appraises g)"
  by (rule exI[of _ "\<lambda>g. g"], rule exI[of _ "\<lambda>g. True"], simp add: ex_bool_eq all_bool_eq)

lemma a_possible_capture_can_exceed_the_present_range_of_this_animal:
  fixes reach far :: nat
  assumes "reach < far"
  shows "(\<exists>separation. separation \<le> reach) \<and> \<not> far \<le> reach \<and> \<not> ((\<exists>separation. separation \<le> reach) \<longrightarrow> far \<le> reach)"
  using assms by auto

lemma a_present_sight_can_move_appetite_toward_a_distinct_unseen_outcome:
  assumes "seen hare" "\<not> seen capture" "prompts hare capture" "\<And>c e. seen c \<Longrightarrow> prompts c e \<Longrightarrow> sought e"
  shows "hare \<noteq> capture \<and> (sought capture \<and> \<not> seen capture) \<and> \<not> (\<forall>g. sought g \<longrightarrow> seen g)"
  using assms by blast

lemma the_foreseeing_director_and_the_animal_which_seeks_food_can_be_distinguished:
  fixes beast instinct directed principal orders rational seeks foresees :: "'a \<Rightarrow> bool"
    and instills :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes creature: "beast animal" and gift: "\<And>x. beast x \<Longrightarrow> instills director x" and knows: "foresees director"
    and rule: "\<And>x. instills director x \<Longrightarrow> instinct x" and move: "\<And>x. instinct x \<Longrightarrow> directed x"
    and plan: "\<And>x. principal x \<Longrightarrow> orders x" and reason: "\<And>x. orders x \<Longrightarrow> rational x"
    and brute: "\<And>x. beast x \<Longrightarrow> \<not> rational x" and anticipation: "\<And>x. foresees x \<Longrightarrow> rational x" and food: "seeks animal"
  shows "(foresees director \<and> instills director animal) \<and> (directed animal \<and> \<not> principal animal) \<and>
    \<not> foresees animal \<and> animal \<noteq> director"
proof -
  have guided: "(seeks animal \<and> directed animal \<and> \<not> principal animal) \<and> \<not> (\<forall>a. seeks a \<longrightarrow> principal a)"
    using aiming_by_instinct_and_ordering_ones_own_means_are_unequal_conditions[where animal=animal and beast=beast and instinct=instinct and directed=directed and principalAim=principal and orders=orders and rational=rational and seeksFood=seeks] creature gift rule move plan reason brute food by blast
  show ?thesis using guided knows gift creature brute anticipation by blast
qed

lemma a_capacity_for_sensitive_hope_can_persist_across_exercise_and_rest:
  shows "\<exists>irascible occasion :: bool \<Rightarrow> bool. (\<forall>t. irascible t) \<and>
    (\<exists>t. irascible t \<and> occasion t) \<and> (\<exists>t. irascible t \<and> \<not> occasion t)"
  by (rule exI[of _ "\<lambda>t. True"], rule exI[of _ "\<lambda>t. t"], simp add: ex_bool_eq all_bool_eq)

lemma a_quail_in_a_tree_can_be_nearer_yet_cease_to_be_within_reach:
  fixes near far reach :: nat
  assumes closer: "near < far" and ground: "far \<le> reach"
  defines "catchable \<equiv> (\<lambda>d inTree. d \<le> reach \<and> \<not> inTree)"
  shows "catchable far False \<and> \<not> catchable near True \<and> near \<le> reach \<and>
    \<not> (\<forall>d e t u. d < e \<longrightarrow> catchable e t \<longrightarrow> catchable d u)"
proof -
  have fails: "\<not> (\<forall>d e t u. d < e \<longrightarrow> catchable e t \<longrightarrow> catchable d u)"
    using closer ground unfolding catchable_def by blast
  show ?thesis using closer ground fails unfolding catchable_def by auto
qed

end
