theory An_Injury_Remembered_And_A_Second_Occasion_Of_Anger
  imports Moral_Anger_Effects
begin

lemma a_present_wrong_can_explain_the_bodily_heat_of_a_vehement_pursuit_of_redress:
  fixes angry pressed pursues vehement heat outward :: "'e \<Rightarrow> bool"
  assumes passion: "angry e" and presence: "\<forall>x. angry x \<longrightarrow> pressed x"
    and redress: "\<forall>x. angry x \<longrightarrow> pursues x" and force0: "\<forall>x. pressed x \<longrightarrow> vehement x"
    and correspondence: "\<forall>x. pursues x \<longrightarrow> vehement x \<longrightarrow> heat x" and signs: "\<forall>x. heat x \<longrightarrow> outward x"
  shows "heat e \<and> outward e"
proof -
  have trend: "\<forall>x. angry x \<longrightarrow> pursues x \<and> vehement x" using presence redress force0 by blast
  have state: "heat e" by (rule heat_of_anger_in_aquinas_physiology[OF passion trend correspondence])
  then show ?thesis using signs by blast
qed

lemma an_outcry_and_visible_signs_need_not_establish_recognition_or_understanding:
  fixes cries sign0 recognizes understands :: "'e \<Rightarrow> bool"
  assumes "cries e" "sign0 e" "\<not> recognizes e \<and> \<not> understands e"
  shows "(cries e \<and> sign0 e) \<and> \<not> (\<forall>x. sign0 x \<longrightarrow> recognizes x) \<and> \<not> (\<forall>x. cries x \<longrightarrow> understands x)"
  using assms by blast

lemma the_love_already_present_can_be_more_keenly_felt_when_its_good_is_harmed:
  fixes beloved :: "'e \<Rightarrow> 'g" and loves injured reacts :: "'e \<Rightarrow> bool" and felt :: "'e \<Rightarrow> nat"
  assumes same: "beloved quiet = beloved hurt" and prior: "loves quiet \<and> loves hurt" and loss: "injured hurt"
    and answer: "\<forall>e. loves e \<longrightarrow> injured e \<longrightarrow> reacts e"
    and revelation: "\<forall>a b. beloved a = beloved b \<longrightarrow> loves a \<longrightarrow> reacts b \<longrightarrow> felt a < felt b"
  shows "reacts hurt \<and> felt quiet < felt hurt \<and> \<not> (\<forall>a b. beloved a = beloved b \<longrightarrow> felt a = felt b)"
  using assms by (metis less_irrefl)

lemma heat_in_the_loving_and_the_angry_person_does_not_settle_the_end_pursued:
  fixes hot sweet bitter :: "'e \<Rightarrow> bool"
  assumes "hot love \<and> sweet love" "hot anger \<and> bitter anger" "\<forall>x. bitter x \<longrightarrow> \<not> sweet x"
  shows "love \<noteq> anger \<and> \<not> (\<forall>x. hot x \<longrightarrow> sweet x) \<and> \<not> (\<forall>x. hot x \<longrightarrow> \<not> bitter x)"
  using assms by blast

lemma an_unrenewed_memory_and_a_repeated_injury_need_not_give_the_same_history:
  shows "let fading = (\<lambda>t::nat. 4 - t); renewed = (\<lambda>t::nat. 4 + t);
    fuel = (\<lambda>intensity t::nat. 4 - intensity * t)
    in fading 1 > fading 2 \<and> fading 4 = 0 \<and> renewed 1 < renewed 2 \<and> fuel 2 2 = 0 \<and> 0 < fuel 1 2"
  by (simp add: Let_def)

lemma a_greater_second_anger_can_add_to_the_total_and_lessen_anger_with_the_first_offender:
  shows "let previous = (4::nat); firstAfter = (2::nat); secondAfter = (6::nat)
    in (firstAfter < previous \<and> previous < secondAfter) \<and> previous < firstAfter + secondAfter \<and> \<not> (previous \<le> firstAfter)"
  by (simp add: Let_def)

lemma dividing_attention_and_revising_the_first_estimate_can_each_weaken_anger_at_its_first_object:
  fixes old diverted second firstEstimate revisedEstimate :: nat
  assumes division: "0 < diverted \<and> diverted \<le> old" and greater: "old < second"
    and comparison: "old < second \<longrightarrow> revisedEstimate < firstEstimate"
  shows "(old - diverted < old \<and> revisedEstimate < firstEstimate) \<and> old < (old - diverted) + second"
  using assms by presburger

lemma the_comparative_claim_about_heat_requires_a_comparison_of_the_strength_of_pursuits:
  fixes strength heat :: "'e \<Rightarrow> nat" and pursuit :: "'e \<Rightarrow> bool"
  assumes active_case: "pursuit anger" and contrary: "\<forall>e. pursuit e \<longrightarrow> strength e \<le> strength anger"
    and correspondence: "\<forall>e f. pursuit e \<longrightarrow> pursuit f \<longrightarrow> strength e \<le> strength f \<longrightarrow> heat e \<le> heat f"
    and withdrawal: "\<forall>e. \<not> pursuit e \<longrightarrow> heat e \<le> heat anger"
  shows "\<forall>e. heat e \<le> heat anger" using assms by blast

end
