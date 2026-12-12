theory Approximation_Dispensation_And_The_Difference_Between_Custom_And_A_Physical_Premise_Disputed
  imports The_Paschal_Calendar_Gregorys_Tithe_And_The_Meaning_Of_An_Ecclesiastical_Fast_Disputed
begin

lemma the_excellence_of_a_later_covenant_requires_a_later_hour_only_under_a_rule_rank_ordering_hours_by_excellence:
  fixes higher :: "'c \<Rightarrow> 'c \<Rightarrow> bool"
    and hour :: "'c \<Rightarrow> nat"
    and newer older :: "'c"
  assumes "higher newer older"
    "\<forall> c d. higher c d \<longrightarrow> hour d \<le> hour c"
  shows "hour older \<le> hour newer"
  using assms by blast

lemma inability_to_locate_an_exact_instant_defeats_an_hour_rule_only_if_it_demands_such_precision: "\<exists>(l::nat) r c tol. l \<noteq> r \<and> l \<le> c + tol \<and> c \<le> l + tol \<and> r \<le> c + tol \<and> c \<le> r + tol"
  by (rule exI[where x=8], rule exI[where x=10], rule exI[where x=9], rule exI[where x=1]) simp

lemma a_person_relative_mean_conflicts_with_a_common_rule_only_if_the_rule_admits_no_particular_exception:
  fixes withinGeneralClass withinLiteralRule :: "'p \<Rightarrow> bool"
    and usual exceptional :: "'p"
  assumes "withinGeneralClass usual \<and> withinLiteralRule usual"
    "withinGeneralClass exceptional \<and> \<not> withinLiteralRule exceptional"
  shows "(\<exists> p. withinGeneralClass p \<and> withinLiteralRule p) \<and> (\<exists> p. withinGeneralClass p \<and> \<not> withinLiteralRule p)"
  using assms by blast

lemma the_citation_of_chalon_and_the_typology_of_the_passion_give_two_grounds_for_the_historical_hour:
  fixes laterThanCustom commemoratesPassion :: "'t \<Rightarrow> bool"
    and hour :: "'t"
  assumes "laterThanCustom hour"
    "commemoratesPassion hour"
  shows "\<exists> t. laterThanCustom t \<and> commemoratesPassion t"
  by (rule a_liturgical_hour_can_have_both_disciplinary_and_commemorative_grounds[where ninth=hour and laterThanCustom=laterThanCustom and recallsPassion=commemoratesPassion]) (use assms in auto)+

lemma the_night_and_day_typology_of_romans_thirteen_can_distinguish_the_commemorative_roles_of_two_hours:
  fixes represents :: "'t \<Rightarrow> 'c"
    and night day :: "'t"
    and ancient renewed :: "'c"
  assumes "represents night = ancient"
    "represents day = renewed"
    "ancient \<noteq> renewed"
  shows "night \<noteq> day"
  using assms by blast

lemma a_rule_accepting_approximate_observation_does_not_require_its_admissible_times_to_coincide: "\<exists>(l::nat) r c tol. l \<noteq> r \<and> l \<le> c + tol \<and> c \<le> l + tol \<and> r \<le> c + tol \<and> c \<le> r + tol"
  by (rule inability_to_locate_an_exact_instant_defeats_an_hour_rule_only_if_it_demands_such_precision)

lemma an_individually_serious_burden_can_fall_outside_the_intended_literal_application_of_a_common_hour:
  fixes graveBurden intended obliged :: "'p \<Rightarrow> bool"
    and individual :: "'p"
  assumes "graveBurden individual"
    "\<forall> p. graveBurden p \<longrightarrow> \<not> intended p"
    "\<forall> p. obliged p \<longrightarrow> intended p"
  shows "\<not> obliged individual"
  by (rule an_evident_exception_to_a_common_fast_can_fall_outside_the_lawgivers_intention[where person=individual and evidentImpediment=graveBurden and intendedSubject=intended and obligedInThisCase=obliged]) (use assms in auto)+

lemma the_objection_from_wine_requires_the_rank_of_a_single_ascribed_effect_to_fix_every_legal_comparison:
  fixes stronger :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and restricted :: "'g \<Rightarrow> bool"
    and wine meat :: "'g"
  assumes "stronger wine meat"
    "\<not> restricted wine"
    "\<forall> x y. stronger x y \<longrightarrow> restricted y \<longrightarrow> restricted x"
  shows "\<not> restricted meat"
  using assms by blast

lemma one_persons_equal_delight_in_two_foods_does_not_identify_every_persons_preferences:
  fixes enjoyment :: "'p \<Rightarrow> 'g \<Rightarrow> nat"
    and fish meat :: "'g"
    and first second :: "'p"
  assumes "enjoyment first fish = enjoyment first meat"
    "enjoyment second fish \<noteq> enjoyment second meat"
  shows "(\<exists> p. enjoyment p fish = enjoyment p meat) \<and> \<not> (\<forall> p. enjoyment p fish = enjoyment p meat)"
  using assms by blast

lemma permissions_for_some_observances_transfer_to_lent_only_under_an_assumption_of_uniform_custom:
  fixes permitted :: "'r \<Rightarrow> bool"
    and elsewhere lent :: "'r"
  assumes "permitted elsewhere"
    "\<forall> x y. permitted x \<longrightarrow> permitted y"
  shows "permitted lent"
  using assms by blast

lemma the_report_of_custom_and_the_further_empirical_rationale_for_its_selection_have_distinct_roles:
  fixes historicallyJudgedEspeciallyAttractive restricted :: "'g \<Rightarrow> bool"
    and food :: "'g"
  assumes "historicallyJudgedEspeciallyAttractive food"
    "\<forall> g. historicallyJudgedEspeciallyAttractive g \<longrightarrow> restricted g"
  shows "\<exists> g. historicallyJudgedEspeciallyAttractive g \<and> restricted g"
  by (rule the_historical_food_selection_depends_on_a_further_empirical_comparison[where food=food and judgedEspeciallyAttractive=historicallyJudgedEspeciallyAttractive and singledOutByDiscipline=restricted]) (use assms in auto)+

lemma an_assumed_longer_duration_and_a_greater_initial_effect_can_rank_two_objects_differently:
  fixes initialEffect duration :: "'g \<Rightarrow> nat"
    and first second :: "'g"
  assumes "initialEffect second < initialEffect first"
    "duration first < duration second"
  shows "\<not> (\<forall> x y. initialEffect y < initialEffect x \<longrightarrow> duration y \<le> duration x)"
  using assms by (meson not_less)

lemma a_majority_comparison_can_hold_even_in_the_presence_of_a_person_with_the_reverse_preference: "\<exists>p::nat \<Rightarrow> bool. p 0 \<and> p 1 \<and> \<not> p 2"
  by (rule exI[where x="\<lambda>n::nat. n < 2"]) simp

lemma a_general_restriction_a_lenten_extension_and_a_diversity_of_local_customs_are_distinct_legal_scopes: "\<exists>r::bool \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool. (\<forall>s l. r s l True) \<and> (\<forall>l. r True l False) \<and> \<not> r False False False \<and> r False True False"
  by (rule exI[where x="\<lambda>s l core. core \<or> s \<or> l"]) simp

end
