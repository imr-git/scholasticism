theory Aquinas_TheRealGroundOfRelativeNames
  imports Lombard_Essence_And_Origin_Arguments Aquinas_CountingImmanentOrigins
begin

lemma a_ban_on_predicating_relations_would_exclude_an_intrinsic_relation_if_it_applied_to_every_mode_of_predication:
  fixes fatherhood :: "'kind"
    and relative intrinsic predicable :: "'kind \<Rightarrow> bool"
  assumes "relative fatherhood"
    "\<forall> f. relative f \<longrightarrow> \<not> predicable f"
    "\<forall> f. intrinsic f \<longrightarrow> predicable f"
  shows "\<not> intrinsic fatherhood \<and> \<not> (\<exists> f. relative f \<and> intrinsic f)"
  using assms by auto

lemma the_identity_comparison_would_exclude_real_paternity_if_it_identified_the_personal_endpoints:
  fixes father son :: "'person"
    and paternal :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "father = son"
    "\<forall> p q. paternal p q \<longrightarrow> p \<noteq> q"
  shows "\<not> paternal father son"
  using assms by auto

lemma equating_all_origins_on_the_side_of_their_principle_would_carry_the_creature_case_to_generation:
  fixes creation generation :: "'kind"
    and fromPrinciple groundedAtSource :: "'kind \<Rightarrow> bool"
  assumes "fromPrinciple creation \<and> fromPrinciple generation"
    "\<not> groundedAtSource creation"
    "\<forall> p q. fromPrinciple p \<longrightarrow> fromPrinciple q \<longrightarrow> groundedAtSource p \<longrightarrow> groundedAtSource q"
  shows "\<not> groundedAtSource generation"
  using assms by auto

lemma treating_every_relation_consequent_on_intellection_as_imposed_by_thought_would_exclude_both_personal_relations:
  fixes fatherhood sonship :: "'kind"
    and afterIntellect comparisonOnly realRelation :: "'kind \<Rightarrow> bool"
  assumes "afterIntellect fatherhood \<and> afterIntellect sonship"
    "\<forall> f. afterIntellect f \<longrightarrow> comparisonOnly f"
    "\<forall> f. comparisonOnly f \<longrightarrow> \<not> realRelation f"
  shows "\<not> realRelation fatherhood \<and> \<not> realRelation sonship"
  using assms by auto

lemma real_fatherhood_and_sonship_exclude_an_account_on_which_both_personal_names_are_only_mental:
  fixes fatherhood sonship :: "'kind"
    and realGround :: "'kind \<Rightarrow> bool"
    and trulyFather trulySon :: "bool"
  assumes "trulyFather \<and> trulySon"
    "trulyFather \<longrightarrow> realGround fatherhood"
    "trulySon \<longrightarrow> realGround sonship"
  shows "(realGround fatherhood \<and> realGround sonship) \<and> \<not> (\<forall> f. \<not> realGround f)"
  using assms by auto

lemma the_heavy_body_and_logical_species_supply_different_grounds_for_a_comparison:
  fixes weight species :: "'kind"
    and reference inclination classified :: "'kind \<Rightarrow> bool"
  assumes "reference weight \<and> inclination weight"
    "reference species \<and> classified species"
    "\<forall> x. classified x \<longrightarrow> \<not> inclination x"
  shows "(\<exists> x. reference x \<and> inclination x) \<and> (\<exists> x. reference x \<and> \<not> inclination x) \<and> weight \<noteq> species"
  using assms by auto

lemma the_words_origin_and_perfect_expression_supply_the_shared_nature_needed_for_two_real_relations:
  fixes father word :: "'person"
    and nature expression :: "'person \<Rightarrow> 'kind"
    and origin order realRelation :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "origin word father"
    "expression word = nature father"
    "nature word = expression word"
    "\<forall> p q. origin p q \<longrightarrow> nature p = nature q \<longrightarrow> order p q"
    "\<forall> p q. order p q \<longrightarrow> realRelation p q \<and> realRelation q p"
  shows "(origin word father \<and> nature word = nature father) \<and> (realRelation word father \<and> realRelation father word)"
  proof -
  have o1: "origin word father \<and> nature word = nature father" using the_words_perfect_intelligible_origin_excludes_difference_of_nature_without_erasing_the_relation_of_origin[where father=father and word=word and nature=nature and expressed=expression and origin=origin, OF assms(1-3)] by blast
  have r: "realRelation word father \<and> realRelation father word" by (rule real_relations_from_origins_in_the_same_nature[where source=father and proceeding=word and nature=nature and proceedsFrom=origin and sharesOrder=order and reallyRelated=realRelation, OF assms(1) conjunct2[OF o1] assms(4-5)])
  show ?thesis using o1 r by blast
qed

lemma a_relative_term_can_be_true_through_reference_to_another_without_describing_a_quality_inhering_in_the_subject:
  fixes father son :: "'person"
    and towards :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and trulyNamed namedAsQuality :: "'person \<Rightarrow> bool"
  assumes "towards father son"
    "\<forall> p q. towards p q \<longrightarrow> trulyNamed p"
    "\<not> namedAsQuality father"
  shows "(trulyNamed father \<and> \<not> namedAsQuality father) \<and> \<not> (\<forall> p. trulyNamed p \<longrightarrow> namedAsQuality p)"
  using assms by auto

lemma sameness_of_divine_nature_in_boethiuss_analogy_leaves_the_two_endpoints_of_generation_distinct:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and begets :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "begets father son"
    "\<forall> p. \<not> begets p p"
    "nature son = nature father"
  shows "(\<exists> p q. begets p q \<and> p \<noteq> q \<and> nature p = nature q) \<and> \<not> (\<forall> p q. nature p = nature q \<longrightarrow> p = q)"
  using to_be_what_the_father_is_and_to_be_who_the_father_is_have_different_truth_conditions_for_the_son[where father=father and son=son and nature=nature and begets=begets, OF assms] assms(1) by metis

lemma the_dependence_of_the_creature_and_the_freedom_of_creation_block_reciprocity_in_one_case:
  fixes god creature :: "'person"
    and depends ordered realRelation :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "depends creature god"
    "\<forall> p q. depends p q \<longrightarrow> ordered p q"
    "\<forall> p q. depends p q \<longrightarrow> realRelation p q"
    "\<forall> p q. realRelation p q \<longrightarrow> ordered p q"
    "\<not> ordered god creature"
  shows "(ordered creature god \<and> realRelation creature god) \<and> \<not> realRelation god creature \<and> \<not> (\<forall> p q. realRelation p q \<longrightarrow> realRelation q p)"
  using assms by blast

lemma the_intellects_real_production_of_a_word_refutes_the_universal_mental_comparison_premise:
  fixes species word :: "'kind"
    and followsMind compared produced realOrigin :: "'kind \<Rightarrow> bool"
  assumes "followsMind species \<and> compared species"
    "followsMind word \<and> produced word"
    "\<forall> w. produced w \<longrightarrow> realOrigin w"
    "\<forall> w. compared w \<longrightarrow> \<not> realOrigin w"
  shows "(\<not> realOrigin species \<and> realOrigin word) \<and> \<not> (\<forall> w. followsMind w \<longrightarrow> compared w)"
  using assms by auto

end
