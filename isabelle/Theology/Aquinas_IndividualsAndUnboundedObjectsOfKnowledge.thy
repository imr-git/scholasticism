theory Aquinas_IndividualsAndUnboundedObjectsOfKnowledge
  imports Aquinas_PossibilityPrivationAndTheirProperMeasure
begin

lemma divine_immateriality_excludes_singular_knowledge_only_if_the_human_limitation_increases_with_immateriality:
  fixes human god :: "'kind"
    and moreImmaterial :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and knowsSingulars :: "'kind \<Rightarrow> bool"
  assumes "moreImmaterial god human"
    "\<not> knowsSingulars human"
    "\<forall> x y. moreImmaterial x y \<longrightarrow> \<not> knowsSingulars y \<longrightarrow> \<not> knowsSingulars x"
  shows "\<not> knowsSingulars god"
  using assms by auto

lemma the_sensible_mode_of_receiving_a_species_excludes_divine_knowledge_only_if_required_of_every_knower:
  fixes god :: "'kind"
    and knowsIndividual materialReception :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. knowsIndividual x \<longrightarrow> materialReception x"
    "\<not> materialReception god"
  shows "\<not> knowsIndividual god"
  using assms by auto

lemma the_objection_from_prime_matter_requires_every_likeness_to_include_its_potential_mode:
  fixes god :: "'kind"
    and knowsThisIndividual resemblesMatter sharesPotentialMode :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. knowsThisIndividual x \<longrightarrow> resemblesMatter x"
    "\<forall> x. resemblesMatter x \<longrightarrow> sharesPotentialMode x"
    "\<not> sharesPotentialMode god"
  shows "\<not> knowsThisIndividual god"
  using assms by auto

lemma the_divine_gaze_in_aquinass_proverb_applies_to_each_particular_human_way:
  fixes traveler :: "'person"
    and path :: "'kind"
    and wayOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and seenByGod :: "'kind \<Rightarrow> bool"
  assumes "wayOf path traveler"
    "\<forall> r p. wayOf r p \<longrightarrow> seenByGod r"
  shows "\<exists> r. wayOf r traveler \<and> seenByGod r"
  using assms by auto

lemma the_hebrew_proverb_distinguishes_self_assessment_from_the_lords_weighing_of_the_spirit:
  fixes traveler :: "'person"
    and way spirit :: "'kind"
    and seesAsClean :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and weighs knows :: "'kind \<Rightarrow> bool"
  assumes "seesAsClean traveler way"
    "weighs spirit"
    "\<forall> x. weighs x \<longrightarrow> knows x"
  shows "seesAsClean traveler way \<and> knows spirit"
  using assms by auto

lemma aristotles_objection_to_knowledge_by_like_exposes_the_absence_of_strife_in_the_empedoclean_god:
  fixes divineSphere creature :: "'person"
    and strife :: "'kind"
    and hasElement knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> hasElement divineSphere strife"
    "\<forall> x k. knows x k \<longrightarrow> hasElement x k"
    "knows creature strife"
  shows "knows creature strife \<and> \<not> knows divineSphere strife"
  using assms by auto

lemma shared_descriptions_do_not_by_themselves_identify_socrates_as_this_individual:
  fixes first second :: "'person"
    and description :: "'person \<Rightarrow> 'kind"
    and appliedTo previouslyIdentified :: "'person \<Rightarrow> bool"
  assumes "description first = description second"
    "first \<noteq> second"
    "appliedTo first"
    "\<forall> x. appliedTo x \<longrightarrow> previouslyIdentified x"
  shows "\<not> (\<forall> x y. description x = description y \<longrightarrow> x = y) \<and> previouslyIdentified first"
  using assms(1,2,3) assms(4)[rule_format, of first] by blast

lemma divine_causal_knowledge_reaches_both_the_common_form_and_this_individuals_matter:
  fixes individual :: "'person"
    and singular :: "'person \<Rightarrow> bool"
    and matter form :: "'person \<Rightarrow> 'kind"
    and produces knows :: "'kind \<Rightarrow> bool"
    and knowsIndividual :: "'person \<Rightarrow> bool"
  assumes "\<forall> x. singular x \<longrightarrow> produces (matter x) \<and> produces (form x)"
    "\<forall> f. produces f \<longrightarrow> knows f"
    "\<forall> x. knows (matter x) \<longrightarrow> knows (form x) \<longrightarrow> knowsIndividual x"
    "singular individual"
  shows "knows (matter individual) \<and> knows (form individual) \<and> knowsIndividual individual"
  using knowledge_of_singulars_through_individuating_principles[where singular=singular and matter=matter and form=form and produces=produces and knows=knows and knowsIndividual=knowsIndividual, OF assms(1,2,3), rule_format, of individual] assms(1)[rule_format, of individual] assms(2)[rule_format, of "matter individual"] assms(2)[rule_format, of "form individual"] assms(4) by blast

lemma a_species_immaterial_in_itself_need_not_result_from_abstracting_away_individual_conditions:
  fixes essence :: "'kind"
    and immaterial abstractedFromIndividual causesIndividualPrinciples :: "'kind \<Rightarrow> bool"
  assumes "immaterial essence \<and> causesIndividualPrinciples essence"
    "\<not> abstractedFromIndividual essence"
  shows "causesIndividualPrinciples essence \<and> \<not> (\<forall> x. immaterial x \<longrightarrow> abstractedFromIndividual x)"
  using assms by auto

lemma an_immaterial_mode_of_being_is_compatible_with_power_extending_to_material_things:
  fixes form matter :: "'kind"
    and materiallyConditioned :: "'kind \<Rightarrow> bool"
    and activeRange knownBy :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> materiallyConditioned form"
    "activeRange form matter"
    "\<forall> f x. activeRange f x \<longrightarrow> knownBy x f"
  shows "knownBy matter form \<and> \<not> materiallyConditioned form"
  using assms by auto

lemma the_positive_being_of_matter_can_ground_a_likeness_even_where_potentiality_differs_from_pure_act:
  fixes matter :: "'kind"
    and hasBeing likeInBeing likeAsPotency :: "'kind \<Rightarrow> bool"
  assumes "hasBeing matter"
    "\<forall> x. hasBeing x \<longrightarrow> likeInBeing x"
    "\<not> likeAsPotency matter"
  shows "likeInBeing matter \<and> \<not> likeAsPotency matter"
  using assms by auto

lemma an_unbounded_series_exceeds_each_finite_stage_of_a_sequential_knower:
  fixes stage :: "nat"
  shows "\<exists> n. stage < n \<and> \<not> n \<le> stage"
  by (intro exI[where x="Suc stage"]) simp

lemma the_objection_rules_out_comprehension_by_requiring_a_completed_traversal:
  fixes numbers :: "'kind"
    and comprehended completedTraversal :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. comprehended x \<longrightarrow> completedTraversal x"
    "\<not> completedTraversal numbers"
  shows "\<not> comprehended numbers"
  using assms by auto

lemma the_objection_infers_a_finite_numerical_measure_from_the_divine_measure_of_truth:
  fixes numbers :: "'kind"
    and known measured numericallyBounded :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. known x \<longrightarrow> measured x"
    "\<forall> x. measured x \<longrightarrow> numericallyBounded x"
    "\<not> numericallyBounded numbers"
  shows "\<not> known numbers"
  using assms by auto

lemma there_is_no_last_natural_number_even_when_each_number_is_within_the_range_of_knowledge:
  fixes known :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. known n"
  shows "(\<not> (\<exists> k::nat. \<forall> n. n \<le> k)) \<and> (\<forall> n. known n)"
  proof -
  have unbounded: "\<not> (\<exists>k::nat. \<forall>n. n \<le> k)" proof
    assume "\<exists>k::nat. \<forall>n. n \<le> k"
    then obtain k :: nat where h: "\<forall>n. n \<le> k" by blast
    have "Suc k \<le> k" using h[rule_format, of "Suc k"] .
    then show False by simp
  qed
  show ?thesis using unbounded assms by blast
qed

lemma for_every_index_a_distinct_possible_remains_within_the_reach_of_simple_intelligence:
  fixes itemAt :: "nat \<Rightarrow> 'kind"
    and possible known :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. possible (itemAt n)"
    "\<forall> x. possible x \<longrightarrow> known x"
    "\<forall> n m. n < m \<longrightarrow> itemAt n \<noteq> itemAt m"
  shows "\<forall> n. (\<exists> m. n < m \<and> known (itemAt m) \<and> itemAt n \<noteq> itemAt m)"
  using no_finite_bound_to_distinct_known_possibles[where itemAt=itemAt and possible=possible and known=known, OF assms] .

lemma endless_distinct_acts_of_an_abiding_rational_creature_give_unbounded_knowledge_by_vision:
  fixes thought :: "nat \<Rightarrow> 'person"
    and timeOf :: "nat \<Rightarrow> 'kind"
    and actualAt :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and seen :: "'person \<Rightarrow> bool"
  assumes "\<forall> n. actualAt (thought n) (timeOf n)"
    "\<forall> x t. actualAt x t \<longrightarrow> seen x"
    "\<forall> n m. n < m \<longrightarrow> thought n \<noteq> thought m"
  shows "\<forall> n. (\<exists> m. n < m \<and> seen (thought m) \<and> thought n \<noteq> thought m)"
  proof
  fix n
  show "\<exists>m. n < m \<and> seen (thought m) \<and> thought n \<noteq> thought m" using assms(1)[rule_format, of "Suc n"] assms(2)[rule_format, of "thought (Suc n)" "timeOf (Suc n)"] assms(3)[rule_format, of n "Suc n"] by (intro exI[where x="Suc n"]) auto
qed

lemma every_finite_list_of_indices_omits_a_larger_known_number:
  fixes stages :: "nat list"
    and known :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. known n"
  shows "\<exists> n. (\<forall> d. d \<in> set stages \<longrightarrow> d < n) \<and> known n"
  proof -
  let ?m = "Max (insert 0 (set stages))"
  have bound: "\<And>d. d \<in> set stages \<Longrightarrow> d \<le> ?m" by (intro Max_ge) auto
  show ?thesis
    apply (rule exI[where x="Suc ?m"])
    using assms bound by (auto simp: less_Suc_eq_le)
qed

lemma adequacy_to_every_number_does_not_require_one_finite_bound_above_every_number:
  shows "(\<forall> n::nat. (\<exists> k. n \<le> k)) \<and> \<not> (\<exists> k::nat. \<forall> n. n \<le> k)"
  proof -
  have noLast: "\<not> (\<exists>k::nat. \<forall>n. n \<le> k)"
  proof
    assume "\<exists>k::nat. \<forall>n. n \<le> k"
    then obtain k :: nat where h: "\<forall>n. n \<le> k" by blast
    have "Suc k \<le> k" using h[rule_format, of "Suc k"] .
    then show False by simp
  qed
  then show ?thesis by auto
qed

lemma infinitely_many_instances_can_share_a_determinate_nature_without_a_bound_on_their_count:
  fixes natureAt :: "nat \<Rightarrow> 'kind"
    and nature :: "'kind"
  assumes "\<forall> n. natureAt n = nature"
  shows "\<forall> n. (\<exists> m. n < m \<and> natureAt m = natureAt n)"
  proof
  fix n
  show "\<exists>m. n < m \<and> natureAt m = natureAt n" using assms[rule_format, of n] assms[rule_format, of "Suc n"] by (intro exI[where x="Suc n"]) simp
qed

end
