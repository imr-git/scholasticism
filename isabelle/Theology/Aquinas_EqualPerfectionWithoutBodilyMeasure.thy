theory Aquinas_EqualPerfectionWithoutBodilyMeasure
  imports Aquinas_WhyTheProcessionsDoNotMultiplySonsOrSpirits
begin

lemma excluding_magnitude_place_time_and_number_excludes_equality_only_under_the_objectors_list_of_quantities:
  fixes comparison :: "'kind"
    and equal dimensional located temporal numbered :: "'kind \<Rightarrow> bool"
  assumes "\<forall> c. equal c \<longrightarrow> dimensional c \<or> located c \<or> temporal c \<or> numbered c"
    "\<not> dimensional comparison \<and> \<not> located comparison \<and> \<not> temporal comparison \<and> \<not> numbered comparison"
  shows "\<not> equal comparison"
  using assms by blast

lemma the_inference_from_shared_form_to_mere_similarity_requires_excluding_equality_as_a_further_comparison:
  fixes father son :: "'person"
    and form :: "'person \<Rightarrow> 'kind"
    and similar equal :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "form father = form son"
    "\<forall> x y. form x = form y \<longrightarrow> similar x y"
    "\<forall> x y. similar x y \<longrightarrow> \<not> equal x y"
  shows "similar father son \<and> \<not> equal father son"
  using assms by blast

lemma treating_every_equal_as_receiving_equality_from_the_other_would_make_the_images_asymmetry_an_obstacle_to_mutual_equality:
  fixes father son :: "'person"
    and equal receivesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "receivesFrom son father \<and> \<not> receivesFrom father son"
    "\<forall> p q. equal p q \<longrightarrow> receivesFrom p q"
  shows "\<not> equal father son \<and> \<not> (equal son father \<and> equal father son)"
  using assms by blast

lemma classifying_every_relational_description_as_a_distinguishing_personal_relation_would_preclude_a_common_equality:
  fixes equality :: "'kind"
    and relative distinguishing common :: "'kind \<Rightarrow> bool"
  assumes "relative equality"
    "\<forall> x. relative x \<longrightarrow> distinguishing x"
    "\<forall> x. distinguishing x \<longrightarrow> \<not> common x"
  shows "distinguishing equality \<and> \<not> common equality"
  using assms by blast

lemma the_creeds_unrestricted_mutual_equality_applies_to_each_pair_including_the_spirit:
  fixes father son spirit :: "'person"
    and divine :: "'person \<Rightarrow> bool"
    and equal coeternal :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "divine father \<and> divine son \<and> divine spirit"
    "father \<noteq> son \<and> spirit \<noteq> son"
    "\<forall> p q. divine p \<longrightarrow> divine q \<longrightarrow> p \<noteq> q \<longrightarrow> equal p q \<and> coeternal p q"
  shows "(equal father son \<and> equal son father) \<and> equal spirit son \<and> coeternal spirit son"
  using assms by metis

lemma differing_degrees_of_essential_greatness_would_contradict_the_numerical_unity_of_the_divine_nature:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and measure :: "'kind \<Rightarrow> nat"
    and greatness :: "'person \<Rightarrow> nat"
  assumes "nature father = nature son"
    "\<forall> p. greatness p = measure (nature p)"
  shows "greatness father = greatness son \<and> \<not> (greatness father < greatness son \<or> greatness son < greatness father)"
  using assms by auto

lemma augustines_comparison_using_connected_virtues_yields_equal_prudence_in_the_human_case_and_equality_of_perfections_in_the_simple_case:
  fixes humanA humanB father son :: "'person"
    and prudence prudentCourage fortitude :: "'person \<Rightarrow> nat"
    and nature :: "'person \<Rightarrow> 'kind"
    and perfection :: "'kind \<Rightarrow> nat"
  assumes "fortitude humanA = fortitude humanB"
    "\<forall> p q. prudence p < prudence q \<longrightarrow> prudentCourage p < prudentCourage q"
    "\<forall> p q. prudentCourage p < prudentCourage q \<longrightarrow> fortitude p < fortitude q"
    "nature father = nature son"
  shows "prudence humanA = prudence humanB \<and> perfection (nature father) = perfection (nature son)"
  using equal_moral_fortitude_requires_equal_prudence_when_the_quality_of_courage_depends_on_its_prudence[where first=humanA and second=humanB and prudence=prudence and prudentCourage=prudentCourage and fortitude=fortitude] assms by metis

lemma an_increase_in_perfection_can_increase_spiritual_greatness_without_increasing_dimensional_bulk:
  fixes first later :: "'kind"
    and bulk perfection greatness :: "'kind \<Rightarrow> nat"
  assumes "bulk first = bulk later"
    "perfection first < perfection later"
    "\<forall> k. greatness k = perfection k"
  shows "greatness first < greatness later \<and> \<not> (\<forall> x y. bulk x = bulk y \<longrightarrow> greatness x = greatness y)"
  using assms by (metis less_irrefl)

lemma one_root_perfection_yields_no_excess_in_its_essential_measure_and_its_two_effects:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and magnitude duration ability :: "'kind \<Rightarrow> nat"
  assumes "nature father = nature son"
  shows "magnitude (nature father) = magnitude (nature son) \<and> duration (nature father) = duration (nature son) \<and> ability (nature father) = ability (nature son)"
  using assms by simp

lemma air_and_fire_can_share_heat_unequally_whereas_the_father_and_son_have_one_perfection_equally:
  fixes air fire father son :: "'person"
    and form :: "'person \<Rightarrow> 'kind"
    and intensity :: "'person \<Rightarrow> nat"
  assumes "form air = form fire \<and> intensity air < intensity fire"
    "form father = form son \<and> intensity father = intensity son"
  shows "(form father = form son \<and> intensity father = intensity son) \<and> \<not> (\<forall> x y. form x = form y \<longrightarrow> intensity x = intensity y)"
  using assms by (metis less_irrefl)

lemma equality_reverses_as_an_adjective_although_the_verb_of_received_equality_does_not:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and equalInPerfection receivesFrom :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "nature father = nature son"
    "\<forall> x y. nature x = nature y \<longrightarrow> equalInPerfection x y"
    "receivesFrom son father"
    "\<not> receivesFrom father son"
  shows "(equalInPerfection father son \<and> equalInPerfection son father) \<and> \<not> (\<forall> x y. equalInPerfection x y \<longrightarrow> receivesFrom x y)"
  using the_images_received_equality_is_reciprocal_in_perfection_and_asymmetric_in_its_origin[where father=father and son=son and nature=nature and equalInPerfection=equalInPerfection and receivesFrom=receivesFrom] assms by blast

lemma the_derived_likeness_of_a_creature_to_its_cause_has_a_direction_that_resemblance_in_a_common_form_need_not_have:
  fixes cause effect :: "'person"
    and receivesFrom resemblesAsDerived :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "receivesFrom effect cause \<and> \<not> receivesFrom cause effect"
    "\<forall> x y. resemblesAsDerived x y \<longleftrightarrow> receivesFrom x y"
  shows "(resemblesAsDerived effect cause \<and> \<not> resemblesAsDerived cause effect) \<and> \<not> (\<forall> p q. resemblesAsDerived p q \<longrightarrow> resemblesAsDerived q p)"
  using assms by blast

lemma two_distinct_persons_with_one_essential_measure_can_be_called_equal_without_an_extra_personal_mark:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and equalInGod :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "father \<noteq> son"
    "nature father = nature son"
    "\<forall> p q. equalInGod p q \<longleftrightarrow> p \<noteq> q \<and> nature p = nature q"
  shows "(equalInGod father son \<and> equalInGod son father) \<and> \<not> equalInGod father father"
  using assms by metis

lemma reifying_every_opposition_as_a_further_relation_precludes_a_last_level_of_mediation:
  fixes relationAt :: "nat \<Rightarrow> 'kind"
    and needsFurther :: "'kind \<Rightarrow> bool"
    and groundedAt :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. groundedAt n \<longrightarrow> needsFurther (relationAt n)"
    "\<forall> n. needsFurther (relationAt n) \<longrightarrow> groundedAt (n+1)"
    "groundedAt 0"
  shows "(\<forall> n. groundedAt n) \<and> \<not> (\<exists> n. groundedAt n \<and> \<not> groundedAt (n+1))"
  proof -
    have all: "groundedAt n" for n
      by (induct n) (use assms in auto)
    show ?thesis using all by blast
  qed

end
