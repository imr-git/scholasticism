theory The_Unequal_Signs_Of_Fear
  imports Moral_Fear_Effects
begin

lemma increasing_heat_within_and_decreasing_heat_without_are_compatible:
  fixes outer inner amount :: nat
  assumes "0 < amount" "amount \<le> outer"
  shows "inner < inner + amount \<and> outer - amount < outer \<and>
    (inner + amount) + (outer - amount) = inner + outer"
  using assms by arith

lemma warmth_in_one_region_leaves_open_the_explanation_of_tremor_in_another:
  fixes fear outwardLoss weak shakes innerWarm thirsty :: "'p \<Rightarrow> bool"
  assumes fright: "fear p" and withdrawal: "\<forall>x. fear x \<longrightarrow> outwardLoss x"
    and instrument: "\<forall>x. outwardLoss x \<longrightarrow> weak x" and sign: "\<forall>x. weak x \<longrightarrow> shakes x"
    and inner: "innerWarm p" and drying: "\<forall>x. innerWarm x \<longrightarrow> thirsty x"
  shows "(shakes p \<and> thirsty p) \<and> \<not> (\<forall>x. thirsty x \<longrightarrow> \<not> shakes x)"
proof -
  have shaking: "shakes p" by (rule trembling_in_aquinas_physiology[OF fright withdrawal instrument sign])
  show ?thesis using shaking inner drying by blast
qed

lemma alternative_causes_of_a_bodily_sign_preclude_an_inference_to_one_route_from_the_sign_alone:
  fixes heat tightening sign :: "'p \<Rightarrow> bool"
  assumes "heat a" "tightening b \<and> \<not> heat b" "\<forall>x. heat x \<longrightarrow> sign x" "\<forall>x. tightening x \<longrightarrow> sign x"
  shows "(sign a \<and> sign b) \<and> \<not> (\<forall>x. sign x \<longrightarrow> heat x)"
  using assms by blast

lemma a_cluster_of_signs_ascribed_to_terror_need_not_mark_every_fear:
  shows "\<exists>fear terror shakes pale chatters :: bool \<Rightarrow> bool.
    (\<forall>x. terror x \<longrightarrow> fear x \<and> shakes x \<and> pale x \<and> chatters x) \<and>
    (\<exists>x. terror x) \<and> (\<exists>x. fear x \<and> \<not> (shakes x \<and> pale x \<and> chatters x))"
  apply (rule exI[of _ "\<lambda>x :: bool. True"])
  apply (rule exI[of _ "\<lambda>x :: bool. x"])+
  by auto

lemma a_common_condition_in_two_members_does_not_make_their_tremor_equal:
  fixes cool :: "'m \<Rightarrow> bool" and mobility shaking :: "'m \<Rightarrow> nat"
  assumes shared: "cool a \<and> cool b" and more: "mobility a < mobility b"
    and comparison: "\<forall>x y. cool x \<longrightarrow> cool y \<longrightarrow> mobility x < mobility y \<longrightarrow> shaking x < shaking y"
  shows "(cool a \<and> cool b \<and> shaking a < shaking b) \<and> \<not> (\<forall>x y. cool x \<longrightarrow> cool y \<longrightarrow> shaking x = shaking y)"
proof -
  have different: "shaking a < shaking b" using shared more comparison by blast
  have unequal: "shaking a \<noteq> shaking b" using different by simp
  show ?thesis using different unequal shared by blast
qed

lemma an_exhortation_addressed_to_weak_knees_can_include_a_trembling_case_without_identifying_the_two_descriptions:
  fixes weak trembles called :: "'p \<Rightarrow> bool"
  assumes "trembles moving" "weak resting \<and> \<not> trembles resting"
    "\<forall>x. trembles x \<longrightarrow> weak x" "\<forall>x. weak x \<longrightarrow> called x"
  shows "(called moving \<and> trembles moving) \<and> (called resting \<and> \<not> trembles resting) \<and> \<not> (\<forall>x. called x \<longrightarrow> trembles x)"
  using assms by blast
end
