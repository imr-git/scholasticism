theory Aquinas_TheGoodOfMorePersonsAndThePeacefulSharingOfGoods
  imports Aquinas_DilutionRenewalAndTheFiniteActionOfTheTreeOfLife Fittingness_Of_Incarnation Common_Moral_Principles_Exceptional_Cases_And_Renewal_Of_Judgment
begin

lemma the_subject_of_contrary_changes_may_be_capable_of_corruption_even_when_every_actual_corruption_is_prevented:
  fixes first :: "'body"
    and admitsBirth admitsDecay decays :: "'body \<Rightarrow> bool"
  assumes "admitsBirth first"
    "\<forall> x. admitsBirth x \<longrightarrow> admitsDecay x"
    "\<not> decays first"
  shows "(admitsDecay first \<and> \<not> decays first) \<and> \<not> (\<forall> x. admitsBirth x \<longrightarrow> decays x)"
  using assms by blast

lemma the_end_of_replacing_lost_members_is_absent_from_a_population_that_can_grow_while_losing_no_one:
  fixes original additional deaths :: "nat"
  assumes "original = 2"
    "0 < additional"
    "deaths = 0"
  shows "original < original + additional - deaths \<and> \<not> (0 < deaths)"
  using assms by arith

lemma the_inference_from_multiple_users_to_a_required_division_depends_on_the_risk_attached_to_their_manner_of_shared_use:
  fixes first second :: "'person"
    and field :: "'good"
    and uses :: "'person \<Rightarrow> 'good \<Rightarrow> bool"
    and conflict :: "'good \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "uses first field \<and> uses second field"
    "\<not> conflict field"
  shows "(\<exists> p q g. p \<noteq> q \<and> uses p g \<and> uses q g \<and> \<not> conflict g) \<and> \<not> (\<forall> p q g. p \<noteq> q \<longrightarrow> uses p g \<longrightarrow> uses q g \<longrightarrow> conflict g)"
  using assms by blast

lemma fulfilling_the_blessing_from_two_first_parents_requires_new_births_if_there_is_no_other_source_of_increase:
  fixes births target :: "nat"
  assumes "2 < target"
    "target \<le> 2 + births"
  shows "0 < births \<and> 2 < 2 + births"
  using assms by arith

lemma making_sin_necessary_for_every_instance_of_human_multiplication_would_make_it_necessary_even_for_the_good_commanded_before_sin:
  fixes upright :: "'course"
    and sins fulfills increases :: "'course \<Rightarrow> bool"
  assumes "\<not> sins upright \<and> fulfills upright"
    "\<forall> c. fulfills c \<longrightarrow> increases c"
  shows "increases upright \<and> \<not> (\<forall> c. increases c \<longrightarrow> sins c)"
  using assms by blast

lemma the_same_human_generation_serves_bodily_propagation_and_the_creators_intention_for_the_individual_person:
  fixes first :: "'state"
    and bodilyGeneration intendsPersons intendsMore institution :: "'state \<Rightarrow> bool"
  assumes "bodilyGeneration first"
    "intendsPersons first"
    "\<forall> s. intendsPersons s \<longrightarrow> intendsMore s"
    "\<forall> s. intendsMore s \<longrightarrow> institution s"
  shows "(bodilyGeneration first \<and> institution first) \<and> intendsMore first"
  using the_end_of_human_multiplication_supports_generation_before_sin[where original=first and multiplicationIntended=intendsMore and ordinaryGeneration=institution and intendedIndividuals=intendsPersons, OF assms(2,3,4)] assms by blast

lemma cajetans_reply_distinguishes_a_good_presupposing_a_fault_as_its_remedy_from_a_good_attainable_while_innocence_lasts:
  fixes upright :: "'course"
    and sins fulfills increases :: "'course \<Rightarrow> bool"
  assumes "\<not> sins upright \<and> fulfills upright"
    "\<forall> c. fulfills c \<longrightarrow> increases c"
  shows "(\<exists> remedy :: bool \<Rightarrow> bool. remedy True \<and> \<not> remedy False) \<and> (increases upright \<and> \<not> (\<forall> c. increases c \<longrightarrow> sins c))"
  proof -
  obtain i :: "bool \<Rightarrow> bool \<Rightarrow> bool" where cases: "i False True" "\<not> i False False" using the_decreed_remedy_and_absolute_power by blast
  have witness: "\<exists>r :: bool \<Rightarrow> bool. r True \<and> \<not> r False" by (intro exI[of _ "i False"]) (use cases in blast)
  show ?thesis using witness making_sin_necessary_for_every_instance_of_human_multiplication_would_make_it_necessary_even_for_the_good_commanded_before_sin[where upright=upright and sins=sins and fulfills=fulfills and increases=increases, OF assms] by blast
qed

lemma adding_a_person_increases_the_number_of_instances_of_a_good_that_is_already_present_without_adding_a_new_kind_of_good:
  fixes first second child :: "'person"
    and kind :: "'person \<Rightarrow> 'kind"
  assumes "first \<noteq> second"
    "child \<noteq> first \<and> child \<noteq> second"
    "kind first = kind second \<and> kind child = kind first"
  shows "(\<exists> a b c. a \<noteq> b \<and> c \<noteq> a \<and> c \<noteq> b \<and> kind c = kind a \<and> kind a = kind b) \<and> \<not> (\<forall> x y. kind x = kind y \<longrightarrow> x = y)"
  using assms by blast

lemma the_preservation_of_a_naturally_dissoluble_body_leaves_in_place_the_natural_ground_of_its_generative_power:
  fixes adam :: "'state"
    and obedient endowed preserved dissoluble generative :: "'state \<Rightarrow> bool"
  assumes "obedient adam"
    "endowed adam"
    "dissoluble adam"
    "\<forall> t. obedient t \<longrightarrow> endowed t \<longrightarrow> preserved t"
    "\<forall> t. dissoluble t \<longrightarrow> generative t"
  shows "(preserved adam \<and> generative adam) \<and> \<not> (\<forall> t. preserved t \<longrightarrow> \<not> generative t)"
  using mortality_in_the_definition_of_the_human_species_is_compatible_with_the_prevention_of_death_on_a_given_course[where adam=adam and obedient=obedient and endowed=endowed and preserved=preserved and dissoluble=dissoluble, OF assms(1,2,3,4)] assms(5) by blast

lemma the_good_of_an_additional_person_is_realized_by_a_birth_even_when_the_species_is_already_preserved:
  fixes before births deaths :: "nat"
  assumes "before = 2"
    "0 < births"
    "deaths = 0"
  shows "(0 < before \<and> before < before + births - deaths) \<and> \<not> (0 < deaths)"
  using the_end_of_replacing_lost_members_is_absent_from_a_population_that_can_grow_while_losing_no_one[where original=before and additional=births and deaths=deaths, OF assms] assms by arith

lemma a_change_in_the_need_to_divide_possessions_can_follow_the_change_in_occasion_for_dispute:
  fixes innocent divided :: "'state"
    and common risk necessary :: "'state \<Rightarrow> bool"
  assumes "common innocent \<and> \<not> common divided"
    "\<not> risk innocent \<and> risk divided"
    "\<forall> s. necessary s \<longleftrightarrow> risk s"
  shows "(\<not> necessary innocent \<and> necessary divided) \<and> \<not> (\<forall> s t. common s \<longrightarrow> common t)"
  using legal_division_of_property_challenges_common_possession_as_an_unchangeable_precept_only_if_the_original_common_condition_commanded_its_permanence[where earlier=innocent and later=divided and commonPossession=common, OF assms(1)] assms(2,3) by blast

end
