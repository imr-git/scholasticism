theory The_Teacher_The_Seven_Children_And_The_Source_Of_Wisdom
  imports Moral_Gifts Exterior_Sources_Of_Volition
begin

lemma the_origin_of_an_infused_virtue_and_the_listing_of_fear_answer_different_questions:
  assumes "given infused" "goodAction infused" "namedGift fear" "\<not> listedVirtue fear"
  shows "(\<exists>h. given h \<and> goodAction h) \<and> \<not> (\<forall>h. namedGift h \<longleftrightarrow> listedVirtue h)"
  using assms by blast

lemma a_shared_opponent_can_violate_two_rules_by_distinct_respects:
  fixes vice :: "'a"
  shows "\<exists>(forbids :: bool \<Rightarrow> 'a \<Rightarrow> bool) rational inspired.
    rational \<noteq> inspired \<and> forbids rational vice \<and> forbids inspired vice"
  by (rule exI[where x="\<lambda>_ x. x = vice"], rule exI[where x=False], rule exI[where x=True], simp)

lemma the_two_crossed_examples_defeat_a_partition_by_intellect_and_appetite:
  assumes "virtue faith \<and> inReason faith" "gift piety \<and> inAppetite piety"
    "\<And>h. inReason h \<Longrightarrow> \<not> inAppetite h"
  shows "\<not> (\<forall>h. virtue h \<longrightarrow> inAppetite h) \<and> \<not> (\<forall>h. gift h \<longrightarrow> inReason h)"
  using assms by blast

lemma charity_blocks_both_exclusive_tests_by_resistance_and_by_likeness_to_christ:
  assumes "virtue charity" "resists charity" "conforms charity"
  shows "\<not> (\<forall>h. virtue h \<longrightarrow> \<not> resists h) \<and> \<not> (\<forall>h. virtue h \<longrightarrow> \<not> conforms h)"
  using assms by blast

lemma wisdom_can_share_a_name_while_its_determining_principles_differ:
  assumes "mover gift = spirit" "mover virtue = reason" "spirit \<noteq> reason" "name gift = name virtue"
  shows "gift \<noteq> virtue \<and> \<not> (\<forall>x y. name x = name y \<longrightarrow> x = y)"
proof -
  have different: "gift \<noteq> virtue" by (rule distinct_movers_explain_the_distinction_of_gifts[where mover=mover and gift=gift and virtue=virtue and spirit=spirit and reason=reason, OF assms(1-3)])
  with assms(4) show ?thesis by blast
qed

lemma the_teachers_more_demanding_lesson_excludes_an_insufficient_degree_of_readiness:
  fixes lower higher :: nat
  assumes "lower < higher"
  shows "\<exists>preparation. lower \<le> preparation \<and> \<not> higher \<le> preparation"
  using assms by auto

lemma suitability_to_two_movers_can_coincide_without_a_unique_specifying_principle:
  shows "\<exists>(fits :: unit \<Rightarrow> bool \<Rightarrow> bool) h. fits h False \<and> fits h True \<and> False \<noteq> True"
  by (rule exI[where x="\<lambda>_ _. True"], simp)

lemma the_three_symbolic_lists_are_distinct_on_the_given_readings:
  fixes gifts theological cardinal :: "'a list"
  assumes "length gifts = 7" "length theological = 3" "length cardinal = 4"
  shows "gifts \<noteq> theological \<and> gifts \<noteq> cardinal"
  using assms by auto

lemma a_rationally_directed_act_can_share_the_exterior_origin_appealed_to_for_gifts:
  fixes act :: "'a" and prior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and selfMoved fromWithout rational :: "'a \<Rightarrow> bool"
  assumes first: "\<forall>a. \<not> prior a act" and mediation: "\<forall>a. selfMoved a \<longrightarrow> (\<exists>b. prior b a)"
    and alternatives: "selfMoved act \<or> fromWithout act" and interior: "rational act"
  shows "(\<exists>a. rational a \<and> fromWithout a) \<and> \<not> (\<forall>a. rational a \<longrightarrow> \<not> fromWithout a)"
  using an_intrinsic_proximate_source_can_act_under_an_exterior_first_mover[where first=act and prior=prior and selfMoved=selfMoved and external=fromWithout and proximate=rational, OF first mediation alternatives interior] by blast

lemma two_restricted_definitions_can_both_satisfy_the_common_account:
  assumes "good v \<and> given v \<and> ruled v" "good g \<and> given g \<and> responsive g" "\<not> ruled g"
  shows "((good v \<and> given v) \<and> (good g \<and> given g)) \<and>
     (v \<noteq> g \<and> \<not> (\<forall>h. good h \<and> given h \<longrightarrow> ruled h))"
  using assms by blast

end
