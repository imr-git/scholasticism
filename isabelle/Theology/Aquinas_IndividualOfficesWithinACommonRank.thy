theory Aquinas_IndividualOfficesWithinACommonRank
  imports Aquinas_AWholeOrderItsOfficesAndTheirDegrees Lombard_Bodies_And_Orders_Arguments
begin

lemma lombards_unequal_members_of_one_order_refute_equality_of_all_properties_as_a_criterion_of_membership:
  fixes first second :: "'angel"
    and rank :: "'angel \<Rightarrow> 'order"
    and dignity :: "'angel \<Rightarrow> nat"
  assumes "rank first = rank second"
    "dignity first < dignity second"
  shows "(rank first = rank second \<and> first \<noteq> second) \<and> \<not> (\<forall> a b. rank a = rank b \<longrightarrow> dignity a = dignity b)"
  using one_heavenly_order_can_include_members_with_unequal_dignity[where first=first and second=second and order=rank and dignity=dignity, OF assms] assms by (metis less_irrefl)

lemma one_agent_sufficient_for_a_specified_task_does_not_imply_one_agent_for_every_distinct_task_of_its_kind:
  fixes first second :: "'agent"
    and one two :: "'task"
    and performs :: "'agent \<Rightarrow> 'task \<Rightarrow> bool"
  assumes "\<forall> a. performs a one \<longleftrightarrow> a = first"
    "\<forall> a. performs a two \<longleftrightarrow> a = second"
    "first \<noteq> second"
  shows "(performs first one \<and> performs second two) \<and> \<not> (\<exists> a. performs a one \<and> performs a two)"
  using assms by metis

lemma two_neighbours_on_different_sides_of_a_rank_boundary_can_be_closer_than_two_members_of_one_rank:
  fixes nearUpper lastLower firstLower :: "nat"
  assumes "nearUpper = 5 \<and> lastLower = 4 \<and> firstLower = 0"
  shows "nearUpper - lastLower < lastLower - firstLower \<and> lastLower < 5 \<and> firstLower < 5 \<and> \<not> nearUpper < 5"
  using assms by auto

lemma the_mutual_call_in_isaiah_requires_more_than_one_seraph_under_the_ordinary_reciprocal_reading:
  fixes caller listener :: "'angel"
    and seraph :: "'angel \<Rightarrow> bool"
    and calls :: "'angel \<Rightarrow> 'angel \<Rightarrow> bool"
  assumes "seraph caller \<and> seraph listener"
    "calls caller listener"
    "\<forall> a. \<not> calls a a"
  shows "(\<exists> a b. seraph a \<and> seraph b \<and> a \<noteq> b) \<and> \<not> (\<forall> a b. seraph a \<longrightarrow> seraph b \<longrightarrow> a = b)"
  using assms by metis

lemma a_broad_classification_of_two_angels_can_be_correct_even_if_it_does_not_recover_each_members_proper_office:
  fixes first second :: "'angel"
    and rank office :: "'angel \<Rightarrow> 'kind"
    and group :: "'kind"
  assumes "rank first = group"
    "rank second = group"
    "office first \<noteq> office second"
  shows "(rank first = rank second \<and> first \<noteq> second) \<and> \<not> (\<forall> a b. rank a = rank b \<longrightarrow> office a = office b)"
  using an_order_can_contain_distinct_angels_with_individual_offices[where first=first and second=second and generalOrder=rank and individualOffice=office and common=group, OF assms] assms(3) by blast

lemma first_middle_and_last_members_of_one_angelic_order_can_retain_a_common_character_without_equal_rank_in_every_respect:
  fixes first middle last :: "'angel"
    and name :: "'angel \<Rightarrow> 'kind"
    and degree :: "'angel \<Rightarrow> nat"
  assumes "name first = name middle \<and> name middle = name last"
    "degree last < degree middle \<and> degree middle < degree first"
  shows "(name first = name last \<and> degree last < degree first) \<and> \<not> (\<forall> a b. name a = name b \<longrightarrow> degree a = degree b)"
  using assms by (metis less_trans less_irrefl)

lemma knowing_that_each_angel_has_a_proper_office_does_not_tell_an_observer_which_of_two_offices_belongs_to_a_particular_angel:
  fixes first second :: "'angel"
    and report :: "'angel \<Rightarrow> 'office"
    and readingOne readingTwo :: "'angel \<Rightarrow> 'office"
  assumes "report first = report second"
    "readingOne first \<noteq> readingOne second"
    "readingTwo first = readingOne second \<and> readingTwo second = readingOne first"
  shows "readingOne first \<noteq> readingTwo first \<and> readingOne second \<noteq> readingTwo second \<and> report first = report second"
  using assms by metis

lemma greater_spatial_proximity_across_two_colours_is_compatible_with_greater_similarity_of_quality_within_one_colour:
  fixes inner edge adjacent :: "'point"
    and gap :: "'point \<Rightarrow> 'point \<Rightarrow> nat"
    and colour :: "'point \<Rightarrow> 'colour"
  assumes "gap edge adjacent < gap edge inner"
    "colour edge = colour inner \<and> colour edge \<noteq> colour adjacent"
  shows "(gap edge adjacent < gap edge inner \<and> colour edge \<noteq> colour adjacent) \<and> \<not> (\<forall> a b c. gap a b < gap a c \<longrightarrow> colour a = colour c \<longrightarrow> colour a = colour b)"
  using assms by blast

end
