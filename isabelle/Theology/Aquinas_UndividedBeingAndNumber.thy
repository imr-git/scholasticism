theory Aquinas_UndividedBeingAndNumber
  imports Aquinas_AeviternityAndCommonMeasures
begin

lemma placing_every_sense_of_one_in_quantity_would_contract_its_range_to_a_single_category:
  fixes spirit :: "'kind"
    and existsHere quantitative one :: "'kind \<Rightarrow> bool"
  assumes "existsHere spirit \<and> \<not> quantitative spirit"
    "\<forall> k. one k \<longrightarrow> quantitative k"
  shows "\<exists> k. existsHere k \<and> \<not> one k"
  using assms by auto

lemma a_division_into_exclusive_and_nonempty_species_would_leave_some_being_outside_unity:
  fixes collection :: "'kind"
    and existing one many :: "'kind \<Rightarrow> bool"
  assumes "existing collection \<and> many collection"
    "\<forall> k. many k \<longrightarrow> \<not> one k"
  shows "\<not> (\<forall> k. existing k \<longrightarrow> one k)"
  using assms by auto

lemma the_redundancy_objection_equates_coextension_with_identity_of_signification:
  fixes being one :: "'kind"
    and meaning :: "'kind \<Rightarrow> nat"
    and sameRange :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sameRange being one"
    "\<forall> x y. sameRange x y \<longrightarrow> meaning x = meaning y"
  shows "meaning being = meaning one"
  using assms by auto

lemma dionysiuss_universal_participation_in_unity_precludes_any_contracting_difference:
  fixes existing one :: "'kind \<Rightarrow> bool"
    and contracts :: "bool"
  assumes "\<forall> k. existing k \<longrightarrow> one k"
    "contracts \<longrightarrow> (\<exists> k. existing k \<and> \<not> one k)"
  shows "\<not> contracts"
  using assms by auto

lemma dissolution_of_the_unity_of_a_composite_ends_the_being_of_the_whole_in_that_form:
  fixes before after :: "'kind"
    and united existsAsWhole :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. existsAsWhole t \<longleftrightarrow> united t"
    "united before"
    "\<not> united after"
  shows "existsAsWhole before \<and> \<not> existsAsWhole after"
  using assms by auto

lemma a_beginning_of_number_and_a_transcendental_condition_need_not_have_the_same_extension:
  fixes immaterial :: "'kind"
    and one numerical quantitative :: "'kind \<Rightarrow> bool"
  assumes "one immaterial \<and> \<not> quantitative immaterial"
    "\<forall> k. numerical k \<longrightarrow> quantitative k"
  shows "\<not> (\<forall> k. one k \<longleftrightarrow> numerical k)"
  using assms by auto

lemma a_unifier_requiring_a_strictly_lower_unifier_at_every_step_conflicts_with_a_least_explanatory_rank:
  fixes least :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and unifies :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> k. rank least \<le> rank k"
    "\<forall> k. \<exists> u. unifies u k \<and> rank u < rank k"
  shows "False"
  proof -
    obtain u where smaller: "rank u < rank least" using assms(2) by blast
    have bound: "rank least \<le> rank u" using assms(1) by blast
    from smaller bound show False by simp
  qed

lemma a_difference_in_number_can_coexist_with_one_species_or_one_source:
  fixes one two :: "'kind"
    and species :: "'kind \<Rightarrow> nat"
  assumes "one \<noteq> two"
    "species one = species two"
  shows "\<not> (\<forall> x y. species x = species y \<longrightarrow> x = y)"
  using assms by auto

lemma adding_the_condition_of_indivision_can_change_a_description_without_adding_another_thing:
  fixes existsHere undivided :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. existsHere k \<longrightarrow> undivided k"
  shows "\<forall> k. (existsHere k \<and> undivided k) \<longleftrightarrow> existsHere k"
  using assms by auto

lemma a_multitude_that_is_one_in_some_respect_blocks_unqualified_exclusion:
  fixes collection :: "'kind"
    and one many :: "'kind \<Rightarrow> bool"
  assumes "one collection \<and> many collection"
  shows "\<not> (\<forall> k. many k \<longrightarrow> \<not> one k)"
  using assms by auto

lemma if_a_whole_could_never_contain_an_opposite_the_units_would_count_against_opposition:
  fixes unit multitude :: "'kind"
    and component opposed :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "component unit multitude"
    "\<forall> x y. opposed x y \<longrightarrow> \<not> component x y"
  shows "\<not> opposed unit multitude"
  using assms by auto

lemma few_and_one_cannot_both_be_the_opposite_of_many_when_opposition_is_treated_as_single_valued:
  fixes one few many :: "'kind"
    and opposite :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "opposite many few"
    "\<forall> x y. opposite many x \<longrightarrow> opposite many y \<longrightarrow> x = y"
    "one \<noteq> few"
  shows "\<not> opposite many one"
  using assms by auto

lemma a_cycle_of_definitions_cannot_respect_strict_priority:
  fixes unity multitude :: "nat"
  assumes "unity < multitude"
    "multitude < unity"
  shows "False"
  using assms by simp

lemma one_and_many_are_incompatible_when_indivision_and_division_are_attributed_in_the_same_respect:
  fixes one many divided :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. one k \<longrightarrow> \<not> divided k"
    "\<forall> k. many k \<longrightarrow> divided k"
  shows "\<forall> k. \<not> (one k \<and> many k)"
  using assms by auto

lemma numerical_measurement_and_privative_opposition_are_two_different_relations:
  fixes unit many :: "'kind"
    and divided :: "'kind \<Rightarrow> bool"
    and measures countedWith :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> divided unit"
    "divided many"
    "countedWith many unit"
    "\<forall> x u. countedWith x u \<longrightarrow> measures u x"
  shows "measures unit many \<and> unit \<noteq> many"
  using unity_opposed_to_division[where one=unit and many=many and divided=divided and measures=measures and countedWith=countedWith, OF assms] by blast

lemma a_privation_in_an_existing_subject_removes_a_particular_form_without_annihilating_its_subject:
  fixes subject :: "'kind"
    and existsHere sees :: "'kind \<Rightarrow> bool"
  assumes "existsHere subject \<and> \<not> sees subject"
  shows "\<not> (\<forall> k. \<not> sees k \<longrightarrow> \<not> existsHere k)"
  using assms by auto

lemma a_part_of_a_heterogeneous_whole_need_not_have_the_form_of_the_whole:
  fixes beam house :: "'kind"
    and part :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and isHouse body :: "'kind \<Rightarrow> bool"
  assumes "part beam house \<and> body beam"
    "isHouse house"
    "\<not> isHouse beam"
  shows "(\<exists> k. part k house \<and> body k) \<and> \<not> (\<forall> k. part k house \<longrightarrow> isHouse k)"
  using assms by auto

lemma two_is_many_absolutely_while_remaining_few_on_a_relative_scale:
  fixes threshold :: "nat"
  assumes "2 < threshold"
  shows "1 < (2::nat) \<and> \<not> threshold \<le> 2"
  using assms by simp

lemma division_can_precede_unity_while_the_apprehension_of_a_multitude_follows_unity:
  fixes being division unity collection :: "nat"
  assumes "being < division"
    "division < unity"
    "unity < collection"
  shows "being < unity \<and> division < collection \<and> division \<noteq> collection"
  using assms by presburger

end
