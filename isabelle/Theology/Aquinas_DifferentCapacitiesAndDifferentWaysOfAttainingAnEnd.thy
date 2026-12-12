theory Aquinas_DifferentCapacitiesAndDifferentWaysOfAttainingAnEnd
  imports Aquinas_AFirstActualityItsPowersAndTheMindThatKnowsItself
begin

lemma the_resemblance_of_human_intellect_to_god_licenses_one_human_power_only_if_it_transmits_the_numerical_simplicity_of_power:
  fixes human god :: "'person"
    and first second :: "'kind"
    and has :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and resembles :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> x y. has god x \<longrightarrow> has god y \<longrightarrow> x = y"
    "resembles human god"
    "\<forall> p q f. resembles p q \<longrightarrow> has p f \<longrightarrow> has q f"
    "has human first \<and> has human second"
  shows "first = second \<and> has god first"
  using assms by metis

lemma the_rank_of_a_power_yields_a_unique_human_power_only_when_the_comparison_is_allowed_to_ignore_its_range:
  fixes human other :: "'kind"
    and rank count :: "'kind \<Rightarrow> nat"
  assumes "rank other < rank human"
    "count other = 1"
    "\<forall> x y. rank x < rank y \<longrightarrow> count y \<le> count x"
    "0 < count human"
  shows "count human = 1 \<and> rank other < rank human"
  proof -
  have bound: "count human \<le> count other" using assms by blast
  show ?thesis using bound assms by arith
qed

lemma one_source_of_the_several_grades_of_being_would_identify_their_sources_of_operation_if_both_orders_matched_point_for_point:
  fixes life thought :: "'kind"
    and substantial operative :: "'kind \<Rightarrow> 'person"
  assumes "substantial life = substantial thought"
    "\<forall> g. operative g = substantial g"
  shows "operative life = operative thought \<and> substantial life = operative thought"
  using assms by metis

lemma the_plant_that_nourishes_itself_without_sensing_separates_two_of_the_powers_listed_by_aristotle:
  fixes plant :: "'person"
    and nutrition perception :: "'kind"
    and has :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "has plant nutrition"
    "\<not> has plant perception"
  shows "nutrition \<noteq> perception \<and> \<not> (\<forall> x. has x nutrition \<longleftrightarrow> has x perception)"
  using assms by metis

lemma four_conditions_of_health_distinguish_an_unattained_end_from_the_many_few_or_zero_intermediate_acts_of_its_attainment:
  fixes limited many few already :: "'kind"
    and reaches :: "'kind \<Rightarrow> bool"
    and steps :: "'kind \<Rightarrow> nat"
  assumes "\<not> reaches limited"
    "reaches many \<and> reaches few \<and> reaches already"
    "steps few < steps many \<and> 0 < steps few"
    "steps already = 0"
    "steps limited < steps many"
  shows "(steps already < steps few \<and> steps few < steps many \<and> reaches many) \<and> (steps limited < steps many \<and> \<not> reaches limited) \<and> \<not> (\<forall> x y. steps x < steps y \<longrightarrow> reaches y \<longrightarrow> reaches x)"
  proof -
  have low: "steps already < steps few" using assms by simp
  show ?thesis using low assms by blast
qed

lemma two_operations_required_for_the_human_end_imply_distinct_powers_when_their_formal_kinds_differ:
  fixes sensing understanding :: "'kind"
    and requiresAct :: "'kind \<Rightarrow> bool"
    and kind :: "'kind \<Rightarrow> 'kind"
    and faculty :: "'kind \<Rightarrow> 'person"
    and determines :: "'person \<Rightarrow> 'kind"
  assumes "requiresAct sensing \<and> requiresAct understanding"
    "kind sensing \<noteq> kind understanding"
    "\<forall> e. kind e = determines (faculty e)"
  shows "(requiresAct sensing \<and> requiresAct understanding \<and> faculty sensing \<noteq> faculty understanding) \<and> \<not> (\<exists> f. \<forall> e. requiresAct e \<longrightarrow> faculty e = f)"
  proof -
  note d = diverse_formal_operations_require_more_than_one_power[where sensitive=sensing and intellectual=understanding and formalKind=kind and facultyOf=faculty and determinesKind=determines, OF assms(2,3)]
  show ?thesis using d assms by metis
qed

lemma powers_of_both_embodied_and_intellectual_operation_can_belong_to_one_soul_without_every_power_being_exercised_through_an_organ:
  fixes soul :: "'person"
    and sense intellect :: "'kind"
    and has :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and organic :: "'kind \<Rightarrow> bool"
  assumes "has soul sense \<and> has soul intellect"
    "organic sense \<and> \<not> organic intellect"
  shows "(has soul sense \<and> has soul intellect \<and> sense \<noteq> intellect) \<and> \<not> (\<forall> f. has soul f \<longrightarrow> organic f)"
  using assms by metis

lemma the_same_perfect_end_can_be_reached_by_many_acts_in_one_case_and_possessed_without_them_in_another:
  fixes human higher :: "'person"
    and endGood :: "'kind"
    and reaches :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and steps :: "'person \<Rightarrow> nat"
  assumes "reaches human endGood \<and> reaches higher endGood"
    "steps higher < steps human"
  shows "(reaches human endGood \<and> reaches higher endGood \<and> steps higher \<noteq> steps human) \<and> \<not> (\<forall> x y. reaches x endGood \<longrightarrow> reaches y endGood \<longrightarrow> steps x = steps y)"
  using assms by (metis less_irrefl)

lemma the_advantage_of_a_single_power_for_an_equal_field_does_not_order_a_wider_field_below_a_narrower_one:
  fixes shared further :: "'kind"
    and narrow wide :: "'kind \<Rightarrow> bool"
  assumes "narrow shared \<and> wide shared"
    "\<forall> x. narrow x \<longrightarrow> wide x"
    "wide further \<and> \<not> narrow further"
  shows "(\<forall> x. narrow x \<longrightarrow> wide x) \<and> (\<exists> x. wide x \<and> \<not> narrow x) \<and> shared \<noteq> further \<and> \<not> (\<forall> x. wide x \<longrightarrow> narrow x)"
  using assms by metis

lemma one_substantial_act_in_one_person_is_compatible_with_distinct_principles_of_two_operations:
  fixes soul :: "'person"
    and sensing thinking :: "'kind"
    and beingOf :: "'kind \<Rightarrow> 'person"
    and faculty :: "'kind \<Rightarrow> 'person"
    and kind :: "'kind \<Rightarrow> 'kind"
    and determines :: "'person \<Rightarrow> 'kind"
  assumes "beingOf sensing = soul \<and> beingOf thinking = soul"
    "kind sensing \<noteq> kind thinking"
    "\<forall> e. kind e = determines (faculty e)"
  shows "(beingOf sensing = beingOf thinking \<and> faculty sensing \<noteq> faculty thinking) \<and> \<not> (\<forall> x y. beingOf x = beingOf y \<longrightarrow> faculty x = faculty y)"
  proof -
  note d = diverse_formal_operations_require_more_than_one_power[where sensitive=sensing and intellectual=thinking and formalKind=kind and facultyOf=faculty and determinesKind=determines, OF assms(2,3)]
  show ?thesis using d assms by metis
qed

end
