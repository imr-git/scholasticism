theory Aquinas_TheGoodOfAWholeAndTheInequalityOfItsMembers
  imports Aquinas_WhyOneSourceCanIntendDiverseEffects
begin

lemma making_each_effect_maximal_in_one_measure_would_force_equality_of_the_measured_effects:
  fixes first second :: "'kind"
    and grade :: "'kind \<Rightarrow> nat"
    and maximum :: "nat"
    and produced :: "'kind \<Rightarrow> bool"
  assumes "produced first \<and> produced second"
    "\<forall> x. produced x \<longrightarrow> grade x = maximum"
  shows "grade first = grade second \<and> \<not> (grade first < grade second)"
  using assms by auto

lemma treating_the_first_equality_that_follows_unity_as_a_rule_for_all_effects_would_rule_out_unequal_creatures:
  fixes first second :: "'kind"
    and grade :: "'kind \<Rightarrow> nat"
    and fromOne :: "'kind \<Rightarrow> bool"
  assumes "grade first \<noteq> grade second"
    "\<forall> x y. fromOne x \<longrightarrow> fromOne y \<longrightarrow> grade x = grade y"
  shows "\<not> (fromOne first \<and> fromOne second)"
  using assms by blast

lemma a_rule_that_every_unequal_gift_requires_an_earlier_inequality_would_require_equal_first_gifts:
  fixes first second :: "'person"
    and desert gift :: "'person \<Rightarrow> nat"
  assumes "desert first = desert second"
    "\<forall> x y. gift x \<noteq> gift y \<longrightarrow> desert x \<noteq> desert y"
  shows "gift first = gift second \<and> \<not> (gift first < gift second)"
  using assms by auto

lemma distinguishing_feast_and_ordinary_days_under_one_sun_requires_no_second_source_of_their_light:
  fixes feast ordinary :: "'kind"
    and sun :: "'person"
    and illuminates :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and appointed :: "'kind \<Rightarrow> bool"
  assumes "illuminates sun feast \<and> illuminates sun ordinary"
    "appointed feast \<and> \<not> appointed ordinary"
  shows "(feast \<noteq> ordinary \<and> (\<exists> s. illuminates s feast \<and> illuminates s ordinary)) \<and> \<not> (\<forall> x y. illuminates sun x \<longrightarrow> illuminates sun y \<longrightarrow> (appointed x \<longleftrightarrow> appointed y))"
  using assms by metis

lemma equal_initial_conditions_and_divergent_free_choices_can_produce_unequal_later_conditions_in_origens_account:
  fixes first second :: "'person"
    and initial choice later :: "'person \<Rightarrow> 'kind"
    and outcome :: "'kind \<Rightarrow> 'kind"
  assumes "initial first = initial second"
    "outcome (choice first) \<noteq> outcome (choice second)"
    "\<forall> p. later p = outcome (choice p)"
  shows "(initial first = initial second \<and> later first \<noteq> later second) \<and> choice first \<noteq> choice second"
  using assms by metis

lemma an_explanation_of_bodily_diversity_by_desert_need_not_make_punishment_the_only_end_of_the_entire_bodily_creation:
  fixes distribution whole :: "'kind"
    and penal goodOfAll :: "'kind \<Rightarrow> bool"
  assumes "penal distribution \<and> goodOfAll whole"
    "\<not> penal whole"
  shows "(distribution \<noteq> whole \<and> goodOfAll whole) \<and> \<not> (\<forall> x. penal distribution \<longrightarrow> goodOfAll x \<longrightarrow> penal x)"
  using assms by metis

lemma augustines_hundred_suns_follow_only_if_similar_prior_offenses_each_require_their_own_sun:
  fixes countSuns :: "nat \<Rightarrow> nat"
  assumes "countSuns 0 = 0"
    "\<forall> n. countSuns (n + 1) = countSuns n + 1"
  shows "countSuns 100 = 100 \<and> \<not> (\<forall> n. countSuns n = 1)"
  proof -
    have step: "countSuns (Suc m) = Suc (countSuns m)" for m using assms(2)[rule_format, of m] by simp
    have c: "countSuns n = n" for n by (induction n) (simp_all add: assms(1) step)
    have bad: "countSuns 0 \<noteq> 1" using assms(1) by simp
    show ?thesis using c[of 100] bad by blast
  qed

lemma representing_distinct_species_by_distinct_ordered_grades_makes_one_uniform_grade_insufficient:
  fixes first second :: "'person"
    and species :: "'person \<Rightarrow> 'kind"
    and grade :: "'person \<Rightarrow> nat"
  assumes "species first \<noteq> species second"
    "\<forall> x y. species x \<noteq> species y \<longrightarrow> grade x < grade y \<or> grade y < grade x"
  shows "grade first \<noteq> grade second \<and> \<not> (\<exists> n. \<forall> x. grade x = n)"
  proof -
    have diff: "grade first \<noteq> grade second" using formal_diversity_entails_unequal_grades[where a=first and b=second and kind=species and grade=grade and exceeds="(<)"] assms by auto
    show ?thesis using diff by metis
  qed

lemma successive_perishable_members_can_preserve_a_species_that_no_one_member_preserves_throughout:
  fixes early late :: "'kind"
    and first :: "'person"
    and alive :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and ofKind :: "'person \<Rightarrow> bool"
  assumes "ofKind first \<and> alive first early"
    "\<not> alive first late"
    "\<exists> p. ofKind p \<and> alive p late"
  shows "((ofKind first \<and> alive first early) \<and> (\<exists> p. ofKind p \<and> p \<noteq> first \<and> alive p late)) \<and> \<not> (\<forall> t. alive first t)"
  using assms by metis

lemma an_animal_with_only_eyes_would_lose_a_capacity_needed_for_its_good_as_a_whole:
  fixes animal :: "'person"
    and needed :: "'kind"
    and partOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and eye otherFunction :: "'kind \<Rightarrow> bool"
  assumes "partOf needed animal"
    "otherFunction needed"
    "\<forall> p. eye p \<longrightarrow> \<not> otherFunction p"
  shows "(\<exists> p. partOf p animal \<and> \<not> eye p) \<and> \<not> (\<forall> p. partOf p animal \<longrightarrow> eye p)"
  using assms by blast

lemma reciprocal_equality_in_the_son_and_father_leaves_room_for_proportionally_equal_creatures_of_unequal_grade:
  fixes father son :: "'person"
    and nature :: "'person \<Rightarrow> 'kind"
    and equalIn derives :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and first second :: "'kind"
    and grade fulfillment :: "'kind \<Rightarrow> nat"
  assumes "nature father = nature son"
    "\<forall> p q. nature p = nature q \<longrightarrow> equalIn p q"
    "derives son father"
    "\<not> derives father son"
    "grade first \<noteq> grade second"
    "fulfillment first = fulfillment second"
  shows "(equalIn father son \<and> equalIn son father) \<and> ((fulfillment first = fulfillment second \<and> grade first \<noteq> grade second) \<and> \<not> (\<forall> x y. fulfillment x = fulfillment y \<longrightarrow> grade x = grade y))"
  using first_disclosure_of_reciprocal_equality_in_the_son_does_not_make_the_son_the_source_of_the_fathers_perfection[where father=father and son=son and nature=nature and equalIn=equalIn and derives=derives] assms by blast

lemma a_house_can_require_different_materials_for_roof_and_foundation_before_either_has_a_claim_of_merit:
  fixes roof base :: "'kind"
    and purpose material :: "'kind \<Rightarrow> 'kind"
    and priorMerit :: "'kind \<Rightarrow> nat"
  assumes "purpose roof \<noteq> purpose base"
    "\<forall> x y. material x = material y \<longrightarrow> purpose x = purpose y"
    "priorMerit roof = priorMerit base"
  shows "(material roof \<noteq> material base \<and> priorMerit roof = priorMerit base) \<and> \<not> (\<forall> x y. material x \<noteq> material y \<longrightarrow> priorMerit x \<noteq> priorMerit y)"
  using assms by blast

end
