theory Aquinas_SupplementGradesAndNumbersOfFruit
  imports Aquinas_SupplementCrownAndFruit
begin

lemma a_gloss_covering_every_difference_in_brightness_has_a_wider_range_than_a_single_virtue_if_the_correspondence_is_exhaustive:
  fixes other :: "'kind"
    and grade bearsFruit continence :: "'kind \<Rightarrow> bool"
  assumes "grade other \<and> \<not> continence other"
    "\<forall> k. grade k \<longrightarrow> bearsFruit k"
  shows "\<exists> k. bearsFruit k \<and> \<not> continence k"
  using assms by auto

lemma the_etymological_appeal_to_fruition_would_make_fruit_common_if_the_two_words_had_one_extension:
  fixes reachesEnd fruition fruit :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. reachesEnd k \<longrightarrow> fruition k"
    "\<forall> k. fruition k \<longrightarrow> fruit k"
  shows "\<forall> k. reachesEnd k \<longrightarrow> fruit k"
  using assms by auto

lemma measuring_fruit_by_difficulty_would_rank_fortitude_above_continence_on_the_objections_comparison:
  fixes fortitude continence :: "'kind"
    and hardship fruit :: "'kind \<Rightarrow> nat"
  assumes "hardship continence < hardship fortitude"
    "\<forall> x y. hardship x < hardship y \<longrightarrow> fruit x < fruit y"
  shows "fruit continence < fruit fortitude"
  using assms by blast

lemma the_necessity_of_food_would_rank_moderation_in_food_higher_if_necessity_determined_the_degree_of_restraint:
  fixes food other :: "'kind"
    and necessity effort fruit :: "'kind \<Rightarrow> nat"
  assumes "necessity other < necessity food"
    "\<forall> x y. necessity x < necessity y \<longrightarrow> effort x < effort y"
    "\<forall> x y. effort x < effort y \<longrightarrow> fruit x < fruit y"
  shows "fruit other < fruit food"
  using assms(1) assms(2,3)[rule_format, where x=other and y=food] by blast

lemma defining_fruit_as_rest_in_the_final_end_would_favor_the_virtues_with_god_as_immediate_object:
  fixes faith :: "'kind"
    and directEnd refresh fruit :: "'kind \<Rightarrow> bool"
  assumes "directEnd faith"
    "\<forall> k. directEnd k \<longrightarrow> refresh k"
    "\<forall> k. refresh k \<longrightarrow> fruit k"
  shows "fruit faith"
  using assms by auto

lemma the_three_cases_in_the_gloss_fall_within_the_general_class_of_continence:
  fixes virgin widow married :: "'kind"
    and assigned continent :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. assigned k \<longrightarrow> k = virgin \<or> k = widow \<or> k = married"
    "continent virgin \<and> continent widow \<and> continent married"
  shows "\<forall> k. assigned k \<longrightarrow> continent k"
  using assms by metis

lemma fruit_as_growth_in_spiritual_disposition_follows_the_authors_primary_ground_for_assigning_it_to_continence:
  fixes continence :: "'kind"
    and frees cultivates fruitful :: "'kind \<Rightarrow> bool"
  assumes "frees continence"
    "\<forall> k. frees k \<longrightarrow> cultivates k"
    "\<forall> k. cultivates k \<longrightarrow> fruitful k"
  shows "fruitful continence"
  using assms by auto

lemma a_general_gloss_about_recompense_cannot_set_the_extension_of_the_narrow_reward:
  fixes good :: "'kind"
    and general narrow :: "'kind \<Rightarrow> bool"
  assumes "general good \<and> \<not> narrow good"
  shows "\<not> (\<forall> k. general k \<longrightarrow> narrow k)"
  using assms by auto

lemma the_earlier_separation_of_general_and_technical_fruit_blocks_the_inference_from_fruition:
  fixes sample :: "'kind"
    and broad narrow :: "'kind \<Rightarrow> bool"
  assumes "broad sample"
    "\<not> narrow sample"
  shows "\<not> (\<forall> k. broad k \<longrightarrow> narrow k)"
  using a_broad_hundredfold_recompense_need_not_carry_the_narrow_technical_title_of_fruit[where martyrdom=sample and broad=broad and narrow=narrow, OF assms] .

lemma the_yield_of_a_crop_depends_on_its_cultivation_and_need_not_be_ordered_by_fatigue:
  fixes first second :: "'kind"
    and fatigue harvest :: "'kind \<Rightarrow> nat"
  assumes "fatigue first < fatigue second"
    "harvest second < harvest first"
  shows "\<not> (\<forall> x y. fatigue x < fatigue y \<longrightarrow> harvest x < harvest y)"
  using assms by (metis less_asym)

lemma necessity_and_the_strength_of_a_pleasure_can_rank_two_activities_differently:
  fixes food other :: "'kind"
    and necessity strength :: "'kind \<Rightarrow> nat"
  assumes "necessity other < necessity food"
    "strength food < strength other"
  shows "\<not> (\<forall> x y. necessity x < necessity y \<longrightarrow> strength x < strength y)"
  using assms by (metis less_asym)

lemma the_seed_and_end_readings_do_not_transfer_every_predicate_of_refreshment_to_technical_fruit:
  fixes fruition :: "'kind"
    and restsInEnd seedGrowth :: "'kind \<Rightarrow> bool"
  assumes "restsInEnd fruition \<and> \<not> seedGrowth fruition"
  shows "\<not> (\<forall> k. restsInEnd k \<longrightarrow> seedGrowth k)"
  using assms by auto

lemma twelve_and_three_cannot_both_be_the_cardinality_of_one_fixed_list:
  fixes count :: "nat"
  assumes "count = 12"
  shows "count \<noteq> 3"
  using assms by simp

lemma a_classification_covering_every_saved_person_precludes_specialness_only_if_special_means_nonuniversal:
  fixes saved inThree hasFruit :: "'person \<Rightarrow> bool"
  assumes "\<forall> p. saved p \<longrightarrow> inThree p"
    "\<forall> p. inThree p \<longrightarrow> hasFruit p"
  shows "\<not> (\<exists> p. saved p \<and> \<not> hasFruit p)"
  using assms by auto

lemma thirty_sixty_and_one_hundred_form_neither_an_arithmetic_nor_a_geometric_progression:
  shows "(60 - 30::nat) = 30 \<and> (100 - 60::nat) = 40 \<and> (60*60::nat) \<noteq> 30*100 \<and> (3*100::nat) = 5*60"
  by simp

lemma a_mutable_convention_cannot_be_the_necessary_ground_of_a_permanent_signification_if_it_can_change_independently:
  fixes first second :: "'kind"
    and gesture sense :: "'kind \<Rightarrow> nat"
  assumes "gesture first \<noteq> gesture second"
    "sense first = sense second"
  shows "\<not> (\<forall> x y. sense x = sense y \<longrightarrow> gesture x = gesture y)"
  using assms by blast

lemma the_three_assignments_have_the_stated_factorizations_and_six_equals_the_sum_of_its_proper_divisors:
  shows "(30::nat) = 3*10 \<and> (60::nat) = 6*10 \<and> (100::nat) = 10*10 \<and> (6::nat) = 1+2+3 \<and> (\<forall>d::nat. 0 < d \<longrightarrow> d < 6 \<longrightarrow> (d dvd 6 \<longleftrightarrow> d = 1 \<or> d = 2 \<or> d = 3))"
  proof -
    have divs: "\<forall>d::nat. 0 < d \<longrightarrow> d < 6 \<longrightarrow> (d dvd 6 \<longleftrightarrow> d=1 \<or> d=2 \<or> d=3)"
    proof (intro allI impI)
      fix d :: nat assume "0 < d" "d < 6"
      then have "d=1 \<or> d=2 \<or> d=3 \<or> d=4 \<or> d=5" by arith
      then show "d dvd 6 \<longleftrightarrow> d=1 \<or> d=2 \<or> d=3" by auto
    qed
    show ?thesis using divs by simp
  qed

lemma the_numerical_objection_fails_when_the_two_catalogues_count_different_kinds:
  fixes spirit seed :: "'kind"
    and count :: "'kind \<Rightarrow> nat"
  assumes "count spirit = 12"
    "count seed = 3"
  shows "spirit \<noteq> seed"
  using assms by auto

lemma common_accidental_rewards_and_last_moment_repentance_are_distinct_answers_to_the_distribution_objection:
  fixes penitent :: "'person"
    and saved practice fruit :: "'person \<Rightarrow> bool"
  assumes "saved penitent \<and> \<not> practice penitent"
    "\<forall> p. fruit p \<longrightarrow> practice p"
  shows "saved penitent \<and> \<not> fruit penitent"
  using assms by auto

lemma the_second_increment_is_four_tens_while_the_first_step_doubles_without_a_common_ratio:
  shows "(60::nat) = 2*30 \<and> (100::nat) = 60+4*10 \<and> (\<forall>n::nat. n^3 \<noteq> 4)"
  proof (intro conjI allI)
    show "(60::nat) = 2*30" by simp
    show "(100::nat) = 60+4*10" by simp
    fix n :: nat
    show "n^3 \<noteq> 4"
    proof (cases "2 \<le> n")
      case True have "(2::nat)^3 \<le> n^3" using True by (intro power_mono) simp_all
      then show ?thesis by auto
    next
      case False then have "n=0 \<or> n=1" by arith
      then show ?thesis by auto
    qed
  qed

lemma conventional_signs_can_preserve_an_order_of_natural_features:
  fixes fingers :: "'kind \<Rightarrow> nat"
    and convention :: "nat \<Rightarrow> nat"
  assumes "\<forall> x y. x < y \<longrightarrow> convention x < convention y"
  shows "\<forall> a b. fingers a < fingers b \<longrightarrow> convention (fingers a) < convention (fingers b)"
  using assms by blast

end
