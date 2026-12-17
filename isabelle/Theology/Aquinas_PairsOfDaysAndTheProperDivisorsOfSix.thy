theory Aquinas_PairsOfDaysAndTheProperDivisorsOfSix
  imports Aquinas_TheBlessingOfPropagationAndTheSanctificationOfRest
begin

lemma equal_reasons_for_distinguishing_creative_works_require_an_additional_day_only_under_an_injective_assignment:
  fixes creation distinction adornment :: "'kind"
    and day :: "'kind \<Rightarrow> nat"
  assumes "creation \<noteq> distinction \<and> creation \<noteq> adornment"
    "\<forall> x y. day x = day y \<longrightarrow> x = y"
  shows "day creation \<noteq> day distinction \<and> day creation \<noteq> day adornment"
  using assms by blast

lemma a_separate_day_for_every_nobler_element_would_extend_the_days_of_water_and_earth_to_air_and_fire:
  fixes earth water air fire :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and ownDay :: "'kind \<Rightarrow> bool"
  assumes "ownDay earth \<and> ownDay water"
    "rank earth < rank air \<and> rank water < rank fire"
    "\<forall> x y. ownDay x \<longrightarrow> rank x < rank y \<longrightarrow> ownDay y"
  shows "ownDay air \<and> ownDay fire"
  using assms by blast

lemma the_differences_among_birds_fish_land_animals_and_humans_do_not_by_themselves_supply_the_rule_for_assigning_separate_days:
  fixes bird fish beast :: "'kind"
    and distance :: "'kind \<Rightarrow> 'kind \<Rightarrow> nat"
    and day :: "'kind \<Rightarrow> nat"
  assumes "distance bird beast \<le> distance bird fish"
    "day bird \<noteq> day beast"
    "day bird = day fish"
  shows "\<not> (\<forall> x y v w. day x \<noteq> day y \<longrightarrow> distance x y \<le> distance v w \<longrightarrow> day v \<noteq> day w)"
  using assms by blast

lemma the_first_day_light_and_the_fourth_day_luminary_collapse_to_a_single_date_if_light_is_the_original_proper_accident_of_that_very_new_subject:
  fixes lightDate bodyDate :: "nat"
    and properCoOrigin :: "bool"
  assumes "lightDate = 1"
    "bodyDate = 4"
    "properCoOrigin \<longrightarrow> lightDate = bodyDate"
  shows "lightDate \<noteq> bodyDate \<and> \<not> properCoOrigin"
  using assms by auto

lemma a_day_with_no_new_institution_would_be_excluded_if_new_institution_were_the_only_ground_for_counting_days:
  fixes seventh :: "'kind"
    and numbered institution :: "'kind \<Rightarrow> bool"
  assumes "\<not> institution seventh"
    "\<forall> d. numbered d \<longrightarrow> institution d"
  shows "\<not> numbered seventh \<and> (numbered seventh \<longrightarrow> \<not> (\<forall> d. numbered d \<longrightarrow> institution d))"
  using assms by blast

lemma the_three_distinctions_match_the_three_works_of_adornment_by_region_across_an_interval_of_three_days:
  fixes heaven water earth :: "'kind"
    and distinguished furnished :: "'kind \<Rightarrow> nat"
    and matching :: "nat \<Rightarrow> nat"
  assumes "\<forall> r. matching (distinguished r) = furnished r"
    "distinguished heaven = 1"
    "distinguished water = 2"
    "distinguished earth = 3"
    "furnished heaven = 4"
    "furnished water = 5"
    "furnished earth = 6"
  shows "matching 1 = 1 + 3 \<and> matching 2 = 2 + 3 \<and> matching 3 = 3 + 3"
  proof -
  note h = three_regions_pair_the_works_of_distinction_and_adornment[where heavens=heaven and waters=water and land=earth and first="1::nat" and second=2 and third=3 and fourth=4 and fifth=5 and sixth=6 and distinguished=distinguished and furnished=furnished and matching=matching, OF assms]
  show ?thesis using h by simp
qed

lemma the_positive_proper_divisors_of_six_are_one_two_and_three_and_their_sum_is_six:
  shows "filter (\<lambda>d. 6 mod d = 0) [1..<6::nat] = [1,2,3] \<and> sum_list (filter (\<lambda>d. 6 mod d = 0) [1..<6::nat]) = 6"
  by code_simp

lemma the_one_two_three_partition_assigns_distinct_subjects_to_the_works_even_when_the_overall_week_is_shared:
  fixes augustine other :: "'kind"
    and spiritualFirst threeAdornments :: "'kind \<Rightarrow> bool"
  assumes "spiritualFirst augustine \<and> threeAdornments augustine"
    "\<not> spiritualFirst other \<and> threeAdornments other"
  shows "(threeAdornments augustine \<and> threeAdornments other \<and> augustine \<noteq> other) \<and> \<not> (\<forall> r. threeAdornments r \<longrightarrow> spiritualFirst r)"
  using assms by blast

lemma a_temporally_measured_change_and_the_instant_of_initial_production_need_not_require_equal_intervals:
  fixes beginning changeStart changeEnd :: "nat"
  assumes "changeStart < changeEnd"
  shows "(beginning - beginning = 0 \<and> 0 < changeEnd - changeStart) \<and> beginning - beginning \<noteq> changeEnd - changeStart"
  using assms by arith

lemma several_elements_can_be_included_under_one_visible_region_without_each_having_a_separate_name:
  fixes water lowerAir :: "'kind"
    and included named :: "'kind \<Rightarrow> bool"
  assumes "included water \<and> named water"
    "included lowerAir \<and> \<not> named lowerAir"
  shows "(included water \<and> included lowerAir \<and> water \<noteq> lowerAir) \<and> \<not> (\<forall> e. included e \<longrightarrow> named e)"
  using assms by blast

lemma grouping_animals_by_the_region_they_adorn_can_assign_a_common_day_to_animals_of_different_kinds:
  fixes bird fish :: "'person"
    and region species :: "'person \<Rightarrow> 'kind"
    and day :: "'kind \<Rightarrow> nat"
  assumes "region bird = region fish"
    "species bird \<noteq> species fish"
  shows "(day (region bird) = day (region fish) \<and> species bird \<noteq> species fish) \<and> \<not> (\<forall> x y. day (region x) = day (region y) \<longrightarrow> species x = species y)"
  using assms by metis

lemma a_later_formation_of_a_luminary_can_be_counted_without_a_second_substantial_origin_for_its_light_bearer:
  fixes first fourth :: "'kind"
    and bearer :: "'kind \<Rightarrow> 'person"
    and general determinate :: "'kind \<Rightarrow> bool"
  assumes "bearer first = bearer fourth"
    "general first \<and> \<not> determinate first"
    "general fourth \<and> determinate fourth"
  shows "(bearer first = bearer fourth \<and> first \<noteq> fourth) \<and> (general first \<and> determinate fourth) \<and> \<not> (\<forall> t. general t \<longrightarrow> determinate t)"
  proof -
  note h = the_same_source_can_illuminate_generally_before_receiving_the_determinate_power_used_to_count_the_fourth_day[where first=first and fourth=fourth and sunAt=bearer and general=general and determinate=determinate, OF assms]
  show ?thesis using h assms by blast
qed

lemma cessation_can_distinguish_a_seventh_state_without_any_new_kind_being_instituted_in_it:
  fixes sixth seventh :: "'kind"
    and adding :: "'kind \<Rightarrow> bool"
  assumes "adding sixth"
    "\<not> adding seventh"
  shows "(sixth \<noteq> seventh \<and> \<not> adding seventh) \<and> \<not> (\<forall> t. t \<noteq> sixth \<longrightarrow> adding t)"
  using assms by metis

end
