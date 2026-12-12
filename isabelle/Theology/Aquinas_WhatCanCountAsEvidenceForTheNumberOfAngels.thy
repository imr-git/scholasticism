theory Aquinas_WhatCanCountAsEvidenceForTheNumberOfAngels
  imports Aquinas_WhatAnImmaterialIntelligenceCanReceive Lombard_Missions_And_Guardians_Arguments
begin

lemma if_every_plurality_required_dividing_a_continuous_subject_there_could_be_no_angelic_plurality:
  fixes angels :: "'kind"
    and many divisible continuous :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. many x \<longrightarrow> divisible x"
    "\<forall> x. divisible x \<longrightarrow> continuous x"
    "\<not> continuous angels"
  shows "\<not> divisible angels \<and> \<not> many angels"
  using assms by blast

lemma proximity_to_one_implies_a_smaller_population_only_if_the_order_of_ranks_determines_population:
  fixes higher lower :: "'kind"
    and proximity population :: "'kind \<Rightarrow> nat"
  assumes "proximity lower < proximity higher"
    "\<forall> x y. proximity x < proximity y \<longrightarrow> population y < population x"
  shows "population higher < population lower \<and> \<not> (population lower \<le> population higher)"
  using assms by (meson not_le)

lemma three_distinct_movers_cannot_all_have_distinct_assignments_if_only_two_motions_are_available:
  fixes first second third :: "'person"
    and motion :: "'person \<Rightarrow> bool"
  assumes "(first \<noteq> second \<and> second \<noteq> third) \<and> first \<noteq> third"
  shows "(motion first = motion second \<or> motion second = motion third \<or> motion first = motion third) \<and> \<not> (\<forall> x y. motion x = motion y \<longrightarrow> x = y)"
  using assms by (metis (full_types) bool.exhaust)

lemma a_common_ray_would_require_different_bodily_recipients_only_if_every_distinction_in_its_effects_arose_from_the_recipient:
  fixes first second :: "'kind"
    and endpoint :: "'kind \<Rightarrow> 'kind"
    and celestial :: "'kind \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "\<forall> x y. x \<noteq> y \<longrightarrow> endpoint x \<noteq> endpoint y"
    "celestial (endpoint first) \<and> celestial (endpoint second)"
  shows "\<exists> a b. (celestial a \<and> celestial b) \<and> a \<noteq> b"
  using assms by blast

lemma the_two_scriptural_number_expressions_agree_on_vast_magnitude_but_differ_under_strict_multiplication:
  shows "((1000::nat) * 1000 < 10000 * 10000 \<and> (10000::nat) * 10000 < 10000 * 100000) \<and> (10000 * 100000 :: nat) = 10 * (10000 * 10000)"
  by simp

lemma the_thousands_ministering_and_those_attending_need_not_be_added_as_disjoint_classes:
  fixes seraph :: "'person"
    and mission usual :: "'kind"
    and high :: "'person \<Rightarrow> bool"
    and sent contemplates :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "high seraph"
    "sent seraph mission"
    "\<not> sent seraph usual"
    "\<forall> t. contemplates seraph t"
  shows "(\<exists> p. sent p mission \<and> contemplates p mission) \<and> \<not> (\<forall> p. sent p mission \<longrightarrow> \<not> contemplates p mission)"
  using continuous_contemplation_and_a_rare_external_mission_can_belong_to_one_and_the_same_spirit[where seraph=seraph and mission=mission and usual=usual and high=high and sent=sent and contemplates=contemplates] assms by blast

lemma a_separate_pattern_cannot_be_the_very_nature_of_a_sensible_species_if_that_nature_requires_matter:
  fixes pattern nature :: "'kind"
    and requiresMatter separate :: "'kind \<Rightarrow> bool"
  assumes "requiresMatter nature"
    "separate pattern"
    "\<forall> x. separate x \<longrightarrow> \<not> requiresMatter x"
  shows "pattern \<noteq> nature \<and> \<not> (\<forall> x y. separate x \<longrightarrow> requiresMatter y \<longrightarrow> x = y)"
  using assms by metis

lemma two_models_with_the_same_observed_mover_can_differ_about_an_additional_intelligence:
  fixes first second :: "'kind"
    and observedMover extraIntelligence :: "'kind \<Rightarrow> bool"
  assumes "observedMover first \<and> observedMover second"
    "\<not> extraIntelligence first \<and> extraIntelligence second"
  shows "(first \<noteq> second \<and> (observedMover first \<longleftrightarrow> observedMover second)) \<and> \<not> (\<forall> x. observedMover x \<longrightarrow> extraIntelligence x)"
  using assms by metis

lemma maimonidess_broader_use_of_angel_can_include_a_human_envoy_and_a_natural_force_without_reclassifying_them_as_separate_intellects:
  fixes envoy force mind :: "'kind"
    and calledAngel separateIntellect :: "'kind \<Rightarrow> bool"
  assumes "calledAngel envoy \<and> (calledAngel force \<and> calledAngel mind)"
    "\<not> separateIntellect envoy \<and> (\<not> separateIntellect force \<and> separateIntellect mind)"
  shows "(envoy \<noteq> mind \<and> force \<noteq> mind) \<and> \<not> (\<forall> x. calledAngel x \<longrightarrow> separateIntellect x)"
  using assms by metis

lemma a_separate_active_intellect_in_addition_to_nine_sphere_intellects_changes_a_literal_count:
  fixes sphereIntellects additionalActive :: "nat"
  assumes "sphereIntellects = 9 \<and> additionalActive = 1"
  shows "sphereIntellects + additionalActive = 10 \<and> sphereIntellects < sphereIntellects + additionalActive"
  using assms by simp

lemma greater_perfection_alone_cannot_determine_a_multitude_without_a_rule_relating_perfection_to_the_relevant_measure:
  fixes material intellectual :: "'kind"
    and perfection abundance :: "'kind \<Rightarrow> nat"
  assumes "perfection material < perfection intellectual"
    "\<forall> x y. perfection x < perfection y \<longrightarrow> abundance x < abundance y"
  shows "abundance material < abundance intellectual \<and> material \<noteq> intellectual"
  using assms by (metis less_irrefl)

lemma the_dialogues_assent_about_justice_does_not_settle_its_open_question_about_a_separate_human_form:
  fixes justice humanity :: "'kind"
    and assents denies openQuestion :: "'kind \<Rightarrow> bool"
  assumes "assents justice \<and> openQuestion humanity"
    "\<forall> k. openQuestion k \<longrightarrow> \<not> assents k \<and> \<not> denies k"
  shows "(assents justice \<and> (\<not> assents humanity \<and> \<not> denies humanity)) \<and> justice \<noteq> humanity"
  using assms by metis

lemma a_plurality_of_distinct_forms_requires_neither_quantitative_parts_nor_an_underlying_continuum:
  fixes left right :: "'kind"
    and form quantitativePart :: "'kind \<Rightarrow> bool"
  assumes "form left \<and> form right"
    "left \<noteq> right"
    "\<not> quantitativePart left \<and> \<not> quantitativePart right"
  shows "(\<exists> x y. (form x \<and> form y) \<and> x \<noteq> y) \<and> \<not> (\<forall> x. form x \<longrightarrow> quantitativePart x)"
  using assms by blast

lemma simplicity_of_each_member_is_compatible_with_two_numerically_distinct_members:
  fixes one another :: "'kind"
    and simple :: "'kind \<Rightarrow> bool"
  assumes "simple one \<and> simple another"
    "one \<noteq> another"
  shows "(\<exists> x y. (simple x \<and> simple y) \<and> x \<noteq> y) \<and> \<not> (\<forall> x y. simple x \<longrightarrow> simple y \<longrightarrow> x = y)"
  using assms by blast

lemma an_intelligence_ordered_to_a_higher_end_would_escape_a_census_based_exclusively_on_observable_motion:
  fixes superior :: "'kind"
    and separate orderedToIntellectual observedMotion :: "'kind \<Rightarrow> bool"
  assumes "separate superior \<and> orderedToIntellectual superior"
    "\<not> observedMotion superior"
  shows "(separate superior \<and> orderedToIntellectual superior) \<and> \<not> (\<forall> x. separate x \<longrightarrow> observedMotion x)"
  using assms by blast

lemma distinct_orders_conceived_by_one_divine_wisdom_can_distinguish_effects_that_have_no_material_recipient:
  fixes first second :: "'person"
    and left right :: "'kind"
    and realizedAs :: "'person \<Rightarrow> 'kind"
    and materialRecipient :: "'person \<Rightarrow> bool"
  assumes "realizedAs first = left \<and> realizedAs second = right"
    "left \<noteq> right"
    "\<not> materialRecipient first \<and> \<not> materialRecipient second"
  shows "(first \<noteq> second \<and> (\<not> materialRecipient first \<and> \<not> materialRecipient second)) \<and> \<not> (\<forall> x y. x \<noteq> y \<longrightarrow> materialRecipient x \<or> materialRecipient y)"
  using assms by metis

end
