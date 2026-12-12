theory Aquinas_TheSixWorksAndTheMeaningOfMorningAndEvening
  imports Aquinas_TheLimitsOfNaturalJudgmentAndThePossibilityOfError
begin

lemma transferring_twilight_to_angelic_knowledge_as_an_admixture_of_error_would_exclude_both_names:
  fixes insight :: "'kind"
    and matutinal vespertine erroneous :: "'kind \<Rightarrow> bool"
  assumes "\<not> erroneous insight"
    "\<forall> x. matutinal x \<or> vespertine x \<longrightarrow> erroneous x"
  shows "\<not> matutinal insight \<and> \<not> vespertine insight"
  using assms by blast

lemma a_complete_reproduction_of_the_daily_cycle_would_require_noon_and_night_as_well_as_its_two_named_boundaries:
  fixes morning evening noon night :: "'kind"
    and used :: "'kind \<Rightarrow> bool"
    and betweenPhases :: "'kind \<Rightarrow> 'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "used morning \<and> used evening"
    "betweenPhases morning noon evening \<and> betweenPhases evening night morning"
    "\<forall> x y z. used x \<longrightarrow> used z \<longrightarrow> betweenPhases x y z \<longrightarrow> used y"
  shows "used noon \<and> used night"
  using assms by blast

lemma three_ways_a_thing_is_present_require_three_classes_of_knowledge_only_if_the_classification_distinguishes_all_three:
  fixes inWord inNature inMind :: "'person"
    and grouping :: "'person \<Rightarrow> 'kind"
  assumes "inWord \<noteq> inNature \<and> inWord \<noteq> inMind \<and> inNature \<noteq> inMind"
    "\<forall> x y. grouping x = grouping y \<longrightarrow> x = y"
  shows "grouping inWord \<noteq> grouping inNature \<and> grouping inWord \<noteq> grouping inMind \<and> grouping inNature \<noteq> grouping inMind"
  using assms by metis

lemma a_pattern_grasped_in_the_art_and_the_work_known_in_its_realization_can_yield_unequal_knowledge_of_one_created_object:
  fixes work :: "'person"
    and pattern realization :: "'kind"
    and known :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and clarity :: "'person \<Rightarrow> 'kind \<Rightarrow> nat"
  assumes "known work pattern \<and> known work realization"
    "clarity work realization < clarity work pattern"
  shows "pattern \<noteq> realization \<and> \<not> (\<forall> p q. known work p \<longrightarrow> known work q \<longrightarrow> clarity work p = clarity work q)"
  using assms by (metis less_irrefl)

lemma the_first_three_creation_days_precede_the_fourth_day_luminaries_and_so_cannot_require_the_already_created_sun_as_their_timekeeper:
  fixes solar :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. solar n \<longrightarrow> 4 \<le> n"
  shows "\<not> solar 1 \<and> \<not> solar 2 \<and> \<not> solar 3"
  using assms by fastforce

lemma one_day_of_angelic_knowledge_can_be_counted_six_times_from_the_six_works_presented_to_it:
  fixes day :: "'kind"
    and underlyingDay :: "nat \<Rightarrow> 'kind"
  assumes "\<forall> n. 1 \<le> n \<longrightarrow> n \<le> 6 \<longrightarrow> underlyingDay n = day"
  shows "underlyingDay 1 = underlyingDay 6 \<and> \<not> (\<forall> i j. underlyingDay i = underlyingDay j \<longrightarrow> i = j)"
  proof -
  have one: "underlyingDay 1 = day" using assms[rule_format, of 1] by simp
  have six: "underlyingDay 6 = day" using assms[rule_format, of 6] by simp
  have different: "(1::nat) \<noteq> 6" by simp
  show ?thesis using one six different by metis
qed

lemma the_same_creature_can_be_known_at_its_origin_in_the_word_and_at_the_terminus_of_its_created_being:
  fixes work :: "'person"
    and word nature :: "'kind"
    and originates terminates morning evening :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "originates work word"
    "terminates work nature"
    "\<forall> x f. originates x f \<longrightarrow> morning x f"
    "\<forall> x f. terminates x f \<longrightarrow> evening x f"
    "word \<noteq> nature"
  shows "\<exists> x f g. morning x f \<and> evening x g \<and> f \<noteq> g"
  using morning_and_evening_knowledge_of_one_creature[where x=work and exemplar=word and ownNature=nature and originates=originates and terminates=terminates and morning=morning and evening=evening] assms by blast

lemma intermediate_clarity_can_be_light_relative_to_ignorance_and_dark_relative_to_vision:
  fixes ignorance natural vision :: "nat"
  assumes "ignorance < natural"
    "natural < vision"
  shows "ignorance < vision \<and> natural \<noteq> ignorance \<and> natural \<noteq> vision"
  using assms by arith

lemma a_single_return_to_the_creator_can_close_one_work_and_begin_attention_to_the_next_without_an_intervening_night:
  fixes closeAt openAt :: "nat \<Rightarrow> nat"
    and n :: "nat"
  assumes "closeAt n = openAt (n + 1)"
  shows "\<not> (\<exists> k. closeAt n < k \<and> k < openAt (n + 1))"
  using assms by auto

lemma noon_can_be_included_as_an_interior_point_without_becoming_a_third_boundary_or_can_name_the_unbounded_divine_object_in_a_different_comparison:
  fixes start noon finish :: "nat"
    and boundedDivine :: "bool"
  assumes "start < noon \<and> noon < finish"
    "\<not> boundedDivine"
  shows "(noon \<noteq> start \<and> noon \<noteq> finish) \<and> \<not> boundedDivine"
  using assms by auto

lemma the_angelic_mind_and_the_external_effect_can_have_distinct_modes_of_being_while_belonging_to_the_same_created_class:
  fixes mind nature :: "'person"
    and evening :: "'kind"
    and created :: "'person \<Rightarrow> bool"
    and grouping :: "'person \<Rightarrow> 'kind"
  assumes "created mind \<and> created nature \<and> mind \<noteq> nature"
    "\<forall> x. created x \<longrightarrow> grouping x = evening"
  shows "grouping mind = grouping nature \<and> \<not> (\<forall> x y. grouping x = grouping y \<longrightarrow> x = y)"
  using assms by metis

end
