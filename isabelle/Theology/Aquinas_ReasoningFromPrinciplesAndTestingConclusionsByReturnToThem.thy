theory Aquinas_ReasoningFromPrinciplesAndTestingConclusionsByReturnToThem
  imports Aquinas_MemoryUnderstandingAndWillAsPowersHabitsAndActs
begin

inductive reasoning_chain79 :: "('point \<Rightarrow> 'point \<Rightarrow> bool) \<Rightarrow> 'point \<Rightarrow> 'point \<Rightarrow> bool" for step where
  start79: "reasoning_chain79 step p p"
| extend79: "reasoning_chain79 step p q \<Longrightarrow> step q r \<Longrightarrow> reasoning_chain79 step p r"

lemma several_stages_in_an_ascent_of_cognition_require_several_powers_only_if_each_new_stage_has_a_new_bearer:
  fixes reasoning understanding :: "'person"
    and stage :: "'person \<Rightarrow> nat"
    and power :: "'person \<Rightarrow> 'kind"
  assumes "stage reasoning < stage understanding"
    "power reasoning = power understanding"
  shows "(reasoning \<noteq> understanding \<and> power reasoning = power understanding) \<and> \<not> (\<forall> a b. stage a < stage b \<longrightarrow> power a \<noteq> power b)"
  using assms by (metis less_irrefl)

lemma the_analogy_between_time_and_eternity_distinguishes_modes_without_already_apportioning_them_to_distinct_cognitive_powers:
  fixes inquiry insight :: "'person"
    and mode faculty :: "'person \<Rightarrow> 'kind"
  assumes "mode inquiry \<noteq> mode insight"
    "faculty inquiry = faculty insight"
  shows "(inquiry \<noteq> insight \<and> mode inquiry \<noteq> mode insight) \<and> \<not> (\<forall> a b. mode a \<noteq> mode b \<longrightarrow> faculty a \<noteq> faculty b)"
  using assms by metis

lemma transferring_the_difference_between_animal_sense_and_reason_to_human_reason_and_angelic_understanding_requires_the_same_gap_in_reach:
  fixes animal human angel :: "'person"
    and truth :: "'kind"
    and reaches :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> reaches animal truth"
    "reaches human truth \<and> reaches angel truth"
  shows "(human \<noteq> animal \<and> animal \<noteq> angel) \<and> (\<exists> x. reaches human x \<and> reaches angel x \<and> \<not> reaches animal x)"
  using assms by metis

lemma augustines_reading_of_genesis_locates_the_image_in_the_rational_principle_by_which_the_human_excels_other_animals:
  fixes reason mind intelligence :: "'person"
    and power :: "'person \<Rightarrow> 'kind"
    and excellence :: "'kind \<Rightarrow> bool"
    and humanPrinciple :: "'kind"
  assumes "excellence (power reason) \<and> excellence (power mind) \<and> excellence (power intelligence)"
    "\<forall> x. excellence x \<longrightarrow> x = humanPrinciple"
  shows "(power reason = power mind \<and> power mind = power intelligence) \<and> power intelligence = humanPrinciple"
  using assms by metis

lemma a_sequence_of_valid_steps_from_an_understood_principle_preserves_truth_at_the_conclusion:
  fixes principle conclusion :: "'person"
    and step :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and holds :: "'person \<Rightarrow> bool"
  assumes "reasoning_chain79 step principle conclusion"
    "holds principle"
    "\<forall> x y. step x y \<longrightarrow> holds x \<longrightarrow> holds y"
  shows "holds conclusion"
  using assms(1,2) by (induction rule: reasoning_chain79.induct) (auto intro: assms(3)[rule_format])

lemma simple_apprehension_at_the_start_and_judgment_at_the_end_can_be_acts_of_the_same_intellectual_power:
  fixes reason understanding :: "'person"
    and principle conclusion :: "'kind"
    and powerAt :: "'kind \<Rightarrow> 'person"
    and earlier :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "powerAt principle = understanding"
    "powerAt conclusion = reason"
    "powerAt principle = powerAt conclusion"
    "earlier principle conclusion"
    "\<forall> x. \<not> earlier x x"
  shows "(reason = understanding \<and> principle \<noteq> conclusion) \<and> earlier principle conclusion"
  proof -
  have e: "reason = understanding" using reasoning_starts_and_ends_in_the_power_of_understanding[where reason=reason and understanding=understanding and initialPrinciple=principle and conclusion=conclusion and powerAt=powerAt] assms by blast
  show ?thesis using e assms by metis
qed

lemma angelic_intuition_and_human_discourse_can_reach_intelligible_truth_with_different_natural_modes:
  fixes angel soul :: "'person"
    and species mode :: "'person \<Rightarrow> 'kind"
    and direct discursive :: "'kind"
    and canIntuit :: "'person \<Rightarrow> bool"
  assumes "mode angel = direct"
    "mode soul = discursive \<and> canIntuit soul"
    "direct \<noteq> discursive"
    "\<forall> x y. species x = species y \<longrightarrow> mode x = mode y"
  shows "(mode angel \<noteq> mode soul \<and> canIntuit soul) \<and> species angel \<noteq> species soul"
  proof -
  note h = discursive_understanding_and_simple_intuition_can_share_a_source_in_wisdom_while_distinguishing_the_natural_modes_of_angel_and_soul[where angel=angel and soul=soul and species=species and mode=mode and direct=direct and discursive=discursive and canIntuit=canIntuit, OF assms]
  show ?thesis using h by blast
qed

lemma ordering_acts_by_their_stage_of_ascent_leaves_the_mapping_from_acts_to_powers_noninjective:
  fixes reason intellect :: "'person"
    and order :: "'person \<Rightarrow> nat"
    and faculty :: "'person \<Rightarrow> 'kind"
  assumes "order reason < order intellect"
    "faculty reason = faculty intellect"
  shows "\<exists> a b. a \<noteq> b \<and> order a < order b \<and> faculty a = faculty b"
  using assms by (metis less_irrefl)

lemma the_temporal_order_of_a_reasoning_process_does_not_prevent_its_target_from_being_apprehended_in_one_judgment:
  fixes first last :: "'person"
    and truth :: "'kind"
    and atTime :: "'person \<Rightarrow> nat"
    and reaches :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and understandsTogether :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "atTime first < atTime last"
    "reaches last truth"
    "\<forall> t k. reaches t k \<longrightarrow> understandsTogether t k"
  shows "(first \<noteq> last \<and> understandsTogether last truth) \<and> (\<exists> t. atTime first < atTime t \<and> understandsTogether t truth)"
  using assms by (metis less_irrefl)

lemma human_and_angelic_cognition_can_differ_in_perfection_without_falling_into_different_genera_of_apprehensible_objects:
  fixes animal human angel :: "'person"
    and truth :: "'kind"
    and reaches :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and intellectual :: "'person \<Rightarrow> bool"
    and grade :: "'person \<Rightarrow> nat"
  assumes "\<not> reaches animal truth \<and> reaches human truth \<and> reaches angel truth"
    "\<forall> p. intellectual p \<longleftrightarrow> reaches p truth"
    "grade human < grade angel"
  shows "(\<not> intellectual animal \<and> intellectual human \<and> intellectual angel) \<and> human \<noteq> angel"
  using assms by (metis less_irrefl)

end
