theory Aquinas_OneAngelicDayAndTheOrderOfTheThingsKnown
  imports Aquinas_PairsOfDaysAndTheProperDivisorsOfSix Lombard_Knowledge_And_Authorship_Arguments
begin

lemma the_summary_in_genesis_two_identifies_first_and_third_days_only_if_its_day_is_the_identical_temporal_interval_used_in_both_clauses:
  fixes first third summary :: "'kind"
    and heaven shrub :: "nat"
    and dated :: "nat \<Rightarrow> 'kind"
  assumes "dated heaven = first"
    "dated shrub = third"
    "dated heaven = summary \<and> dated shrub = summary"
  shows "first = third \<and> dated heaven = dated shrub"
  using assms by metis

lemma creation_together_rules_out_temporally_separate_makings_if_simultaneity_governs_the_dates_of_the_completed_works:
  fixes sky land :: "'kind"
    and t :: "nat"
    and timeMade :: "'kind \<Rightarrow> nat"
    and created :: "'kind \<Rightarrow> bool"
  assumes "created sky \<and> created land"
    "\<forall> x. created x \<longrightarrow> timeMade x = t"
  shows "timeMade sky = timeMade land \<and> (timeMade sky \<noteq> timeMade land \<longrightarrow> \<not> (\<forall> x. created x \<longrightarrow> timeMade x = t))"
  using assms by metis

lemma identifying_a_new_daily_occurrence_with_a_new_kind_would_exclude_the_created_seventh_day:
  fixes day :: "'kind"
    and later madeByGod newlyInstituted :: "'kind \<Rightarrow> bool"
  assumes "later day"
    "\<not> newlyInstituted day"
    "\<forall> d. later d \<longrightarrow> madeByGod d \<longrightarrow> newlyInstituted d"
  shows "\<not> madeByGod day \<and> (madeByGod day \<longrightarrow> \<not> (\<forall> d. later d \<longrightarrow> madeByGod d \<longrightarrow> newlyInstituted d))"
  using assms by blast

lemma instantaneous_execution_of_each_command_excludes_a_later_day_only_if_every_intervening_interval_is_purposeless:
  fixes firstEnd nextStart :: "nat"
    and needless :: "bool"
  assumes "firstEnd < nextStart"
    "\<not> needless"
  shows "\<not> (firstEnd < nextStart \<longrightarrow> needless) \<and> firstEnd \<noteq> nextStart"
  using assms by (metis less_irrefl)

lemma the_ordinals_second_and_third_require_distinct_items_in_the_order_that_is_counted:
  fixes second third :: "'kind"
    and order :: "'kind \<Rightarrow> nat"
  assumes "order second = 2 \<and> order third = 3"
  shows "second \<noteq> third \<and> order second < order third"
  using assms by auto

lemma one_angelic_day_can_know_works_that_differ_in_natural_order_without_successive_acts_of_knowing:
  fixes light plants :: "'kind"
    and oneDay :: "nat"
    and knownIn rank :: "'kind \<Rightarrow> nat"
  assumes "knownIn light = oneDay"
    "knownIn plants = oneDay"
    "rank light < rank plants"
  shows "(knownIn light = knownIn plants \<and> light \<noteq> plants) \<and> \<not> (\<forall> x y. rank x < rank y \<longrightarrow> knownIn x < knownIn y)"
  proof -
  have different: "rank light \<noteq> rank plants" using assms(3) by simp
  note h = distinct_works_can_be_known_in_one_angelic_day[where light=light and plants=plants and oneDay=oneDay and knownIn=knownIn and placeInOrder=rank, OF assms(1,2) different]
  show ?thesis using h assms(3) by (metis less_irrefl)
qed

lemma the_earth_known_in_living_wisdom_and_the_same_earth_known_in_itself_need_not_be_living_in_its_own_nature:
  fixes earth :: "'kind"
    and made inWisdom lifeItself livesByNature :: "'kind \<Rightarrow> bool"
  assumes "made earth"
    "\<forall> x. made x \<longrightarrow> inWisdom x"
    "\<forall> x. lifeItself x \<longrightarrow> livesByNature x"
    "\<not> livesByNature earth"
  shows "(inWisdom earth \<and> \<not> lifeItself earth \<and> \<not> livesByNature earth) \<and> \<not> (\<forall> x. made x \<and> inWisdom x \<longrightarrow> lifeItself x)"
  proof -
  note h = augustines_earth_example_excludes_attaching_life_to_every_created_thing_in_its_own_nature[where earth=earth and made=made and inWisdom=inWisdom and lifeItself=lifeItself and livesByNature=livesByNature, OF assms]
  show ?thesis using h assms(4) by blast
qed

lemma agreement_about_the_initial_elements_and_the_absence_of_actual_animals_leaves_open_four_temporal_intervals:
  fixes successive simultaneous :: "'kind"
    and formedElements actualLife needsFourIntervals :: "'kind \<Rightarrow> bool"
  assumes "formedElements successive \<and> formedElements simultaneous \<and> \<not> actualLife successive \<and> \<not> actualLife simultaneous"
    "needsFourIntervals successive"
    "\<not> needsFourIntervals simultaneous"
  shows "(successive \<noteq> simultaneous \<and> formedElements simultaneous \<and> \<not> actualLife successive) \<and> \<not> (\<forall> r. formedElements r \<longrightarrow> \<not> actualLife r \<longrightarrow> needsFourIntervals r)"
  using assms by blast

lemma a_preference_for_explaining_the_successive_reading_first_does_not_rule_out_simultaneous_making_on_the_other_reading:
  fixes one two :: "'person"
    and told made :: "'person \<Rightarrow> nat"
    and successive simultaneous :: "'kind"
    and favoured received firstToTeach compatible :: "'kind \<Rightarrow> bool"
  assumes "told one \<noteq> told two"
    "made one = made two"
    "favoured successive"
    "received successive"
    "\<forall> r. favoured r \<longrightarrow> received r \<longrightarrow> firstToTeach r"
    "compatible simultaneous"
    "successive \<noteq> simultaneous"
  shows "firstToTeach successive \<and> (\<exists> r. compatible r \<and> r \<noteq> successive) \<and> \<not> (\<forall> x y. told x \<noteq> told y \<longrightarrow> made x \<noteq> made y)"
  using preferring_the_six_day_reading_for_exposition_does_not_make_order_of_speech_decisive_for_time_of_creation[where one=one and two=two and told=told and made=made and successive=successive and simultaneous=simultaneous and letterFavours=favoured and widelyApproved=received and taughtFirst=firstToTeach and compatible=compatible, OF assms] .

lemma the_day_assigned_to_a_shrub_in_power_does_not_fix_the_day_of_its_actual_sprouting:
  fixes initial later :: "'kind"
    and power actual :: "'kind \<Rightarrow> bool"
  assumes "power initial"
    "\<not> actual initial"
    "actual later"
  shows "(power initial \<and> \<not> actual initial \<and> actual later) \<and> initial \<noteq> later"
  proof -
  note h = the_reading_in_terms_of_productive_power_does_not_date_the_actual_appearance_of_each_bird_and_fish_to_that_same_stage[where fifth=initial and later=later and power=power and actual=actual, OF assms]
  show ?thesis using h assms by blast
qed

lemma the_simultaneous_creation_of_two_substances_does_not_force_their_later_distinction_and_adornment_to_occur_simultaneously:
  fixes water earth :: "'kind"
    and created formed :: "'kind \<Rightarrow> nat"
  assumes "created water = created earth"
    "formed water < formed earth"
  shows "(created water = created earth \<and> formed water \<noteq> formed earth) \<and> \<not> (\<forall> x y. created x = created y \<longrightarrow> formed x = formed y)"
  using assms by (metis less_irrefl)

lemma the_succession_of_a_later_day_is_compatible_with_no_new_kind_of_day_being_instituted:
  fixes first seventh :: "'kind"
    and number kind :: "'kind \<Rightarrow> nat"
  assumes "number first < number seventh"
    "kind first = kind seventh"
  shows "(first \<noteq> seventh \<and> kind first = kind seventh) \<and> \<not> (\<forall> x y. number x \<noteq> number y \<longrightarrow> kind x \<noteq> kind y)"
  using assms by (metis less_irrefl)

lemma an_intentionally_ordered_sequence_of_effects_does_not_infer_an_inability_to_produce_them_together:
  fixes single successive :: "'kind"
    and possible actual :: "'kind \<Rightarrow> bool"
  assumes "possible single"
    "actual successive"
    "single \<noteq> successive"
    "\<forall> x y. actual x \<longrightarrow> actual y \<longrightarrow> x = y"
  shows "(possible single \<and> \<not> actual single) \<and> \<not> (\<forall> h. possible h \<longrightarrow> actual h)"
  using assms by blast

lemma the_second_and_third_works_can_have_different_natural_ranks_in_a_single_moment_of_knowledge:
  fixes second third :: "'kind"
    and oneDay :: "nat"
    and knownIn rank :: "'kind \<Rightarrow> nat"
  assumes "knownIn second = oneDay \<and> knownIn third = oneDay"
    "rank second = 2 \<and> rank third = 3"
  shows "(rank second < rank third \<and> knownIn second = knownIn third) \<and> second \<noteq> third"
  proof -
  have rank: "rank second < rank third" using assms(2) by simp
  have left: "knownIn second = oneDay" and right: "knownIn third = oneDay" using assms(1) by auto
  note h = one_angelic_day_can_know_works_that_differ_in_natural_order_without_successive_acts_of_knowing[where light=second and plants=third and oneDay=oneDay and knownIn=knownIn and rank=rank, OF left right rank]
  show ?thesis using h rank by blast
qed

end
