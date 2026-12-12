theory Aquinas_TheFirstDayTheAngelicReadingAndThePowersOfTheSun
  imports Aquinas_NaturalQualitiesAndThePermanenceOfIllumination Lombard_Matter_Light_And_Word_Arguments
begin

lemma an_accidental_quality_cannot_be_first_absolutely_if_its_production_follows_its_substantial_bearer:
  fixes bearer light :: "'kind"
    and rank :: "'kind \<Rightarrow> nat"
    and firstAbsolutely :: "'kind \<Rightarrow> bool"
  assumes "rank bearer < rank light"
    "\<forall> x. firstAbsolutely x \<longrightarrow> (\<forall> y. rank x \<le> rank y)"
  shows "\<not> firstAbsolutely light \<and> bearer \<noteq> light"
  using assms by (metis less_irrefl not_le)

lemma assigning_the_day_night_division_exclusively_to_the_fourth_day_sun_would_exclude_its_first_day_occurrence:
  fixes startSolar :: "nat"
    and dayNight :: "nat \<Rightarrow> bool"
  assumes "startSolar = 4"
    "\<forall> d. dayNight d \<longrightarrow> startSolar \<le> d"
  shows "\<not> dayNight 1"
  using assms by force

lemma the_first_days_cycle_would_require_an_already_instituted_firmament_if_every_such_cycle_were_its_exclusive_motion:
  fixes hasCycle firmament dayNight :: "nat \<Rightarrow> bool"
  assumes "\<forall> d. dayNight d \<longrightarrow> hasCycle d"
    "\<forall> d. hasCycle d \<longrightarrow> firmament d"
    "\<not> firmament 1"
  shows "\<not> hasCycle 1 \<and> \<not> dayNight 1"
  using assms by blast

lemma the_original_goodness_of_the_angels_excludes_an_actual_first_day_evil_as_the_darkness_separated_from_light:
  fixes angel good evil :: "'person \<Rightarrow> bool"
    and needsActualEvil :: "bool"
  assumes "\<forall> p. angel p \<longrightarrow> good p"
    "\<forall> p. good p \<longrightarrow> \<not> evil p"
    "needsActualEvil \<longrightarrow> (\<exists> p. angel p \<and> evil p)"
  shows "\<not> (\<exists> p. angel p \<and> evil p) \<and> \<not> needsActualEvil"
  using assms by blast

lemma the_first_days_need_for_light_settles_its_presence_before_deciding_which_interpretation_of_the_light_is_adopted:
  fixes first :: "'kind"
    and day present spiritual bodily :: "'kind \<Rightarrow> bool"
  assumes "day first"
    "\<forall> x. day x \<longrightarrow> present x"
    "\<forall> x. present x \<longrightarrow> spiritual x \<or> bodily x"
  shows "(present first \<and> (spiritual first \<or> bodily first)) \<and> (\<not> present first \<longrightarrow> \<not> day first)"
  proof -
  note h = illumination_and_the_first_day[where day=first and aDay=day and lightPresent=present and intelligibleLight=spiritual and corporealLight=bodily, OF assms]
  show ?thesis using h assms(2) by blast
qed

lemma one_spiritual_nature_considered_in_itself_and_as_turned_to_the_word_supplies_the_two_descriptions_on_augustines_reading:
  fixes origin conversion :: "'kind"
    and bearer :: "'kind \<Rightarrow> 'person"
    and unformed adheres dark lit :: "'kind \<Rightarrow> bool"
  assumes "bearer origin = bearer conversion"
    "unformed origin"
    "adheres conversion"
    "\<forall> s. unformed s \<longrightarrow> dark s"
    "\<forall> s. adheres s \<longrightarrow> lit s"
  shows "(dark origin \<and> lit conversion \<and> bearer origin = bearer conversion) \<and> (\<exists> p. bearer origin = p \<and> bearer conversion = p)"
  proof -
  note h = the_spiritual_reading_identifies_one_angelic_nature_under_the_contrasting_descriptions_of_darkness_and_light[where before=origin and after=conversion and subject=bearer and unformed=unformed and formed=adheres and calledDark=dark and calledLight=lit, OF assms]
  show ?thesis using h by blast
qed

lemma omitting_the_angels_from_a_narrative_has_different_explanations_in_basil_and_chrysostom:
  fixes basil other :: "'kind"
    and startsWithVisible risksIdolatry priorAngels :: "'kind \<Rightarrow> bool"
  assumes "(startsWithVisible basil \<and> priorAngels basil) \<and> (startsWithVisible other \<and> \<not> priorAngels other)"
    "risksIdolatry other"
  shows "(startsWithVisible basil \<and> priorAngels basil) \<and> (startsWithVisible other \<and> risksIdolatry other) \<and> \<not> (\<forall> x. startsWithVisible x \<longrightarrow> priorAngels x)"
  using assms by blast

lemma the_first_body_and_the_commoner_quality_give_distinct_reasons_for_light_to_precede_more_specific_works_of_distinction:
  fixes light specific :: "'kind"
    and orderOfBody orderOfScope :: "'kind \<Rightarrow> nat"
  assumes "orderOfBody light < orderOfBody specific"
    "orderOfScope light < orderOfScope specific"
  shows "(orderOfBody light < orderOfBody specific \<and> orderOfScope light < orderOfScope specific) \<and> \<not> (orderOfBody specific \<le> orderOfBody light \<or> orderOfScope specific \<le> orderOfScope light)"
  using assms by auto

lemma the_fitting_visibility_of_each_subsequent_work_combines_with_the_first_days_need_for_light_without_postulating_a_spectator:
  fixes first :: "nat"
    and completedAt :: "'kind \<Rightarrow> nat"
    and light observer day :: "nat \<Rightarrow> bool"
    and canSee seen :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes "\<forall> w. first \<le> completedAt w"
    "\<forall> t. first \<le> t \<longrightarrow> light t"
    "\<forall> w. light (completedAt w) \<longrightarrow> canSee w (completedAt w)"
    "\<not> observer first"
    "\<forall> w t. seen w t \<longrightarrow> observer t"
    "\<forall> t. day t \<longrightarrow> light t"
  shows "(\<forall> w. light (completedAt w) \<and> canSee w (completedAt w)) \<and> \<not> (\<exists> w. seen w first) \<and> (\<forall> t. \<not> light t \<longrightarrow> \<not> day t)"
  proof -
  note h = priority_of_light_for_seeing_later_works_does_not_require_an_observer_at_the_first_moment[where firstMoment=first and adornedAt=completedAt and lightAvailable=light and observerPresent=observer and canBeSeen=canSee and seen=seen, OF assms(1,2,3,4,5)]
  show ?thesis using h assms(6) by blast
qed

lemma the_first_accidental_condition_of_an_already_substantially_formed_world_can_come_after_its_subject:
  fixes substance light :: "'kind"
    and date :: "'kind \<Rightarrow> nat"
    and accidental :: "'kind \<Rightarrow> bool"
  assumes "date substance < date light"
    "accidental light"
    "\<forall> x. accidental x \<longrightarrow> date light \<le> date x"
  shows "(accidental light \<and> (\<forall> x. accidental x \<longrightarrow> date light \<le> date x)) \<and> (\<exists> x. date x < date light \<and> \<not> accidental x)"
  using assms by (meson not_le)

lemma the_present_invisibility_of_a_separate_primordial_light_leaves_open_alternatives_that_aquinas_tests_by_further_premises:
  fixes light sun :: "'person"
    and formed :: "'person \<Rightarrow> nat"
    and fromLight accompanies remadeSun separatelyVisible :: "'kind \<Rightarrow> bool"
    and remade conjoined :: "'kind"
  assumes "formed light < formed sun"
    "fromLight remade \<and> remadeSun remade"
    "accompanies conjoined \<and> \<not> remadeSun conjoined"
    "\<not> separatelyVisible remade \<and> \<not> separatelyVisible conjoined"
  shows "(light \<noteq> sun \<and> \<not> (\<forall> h. \<not> separatelyVisible h \<longrightarrow> remadeSun h)) \<and> \<not> (\<forall> h. \<not> separatelyVisible h \<longrightarrow> \<not> remadeSun h)"
  proof -
  note h = the_present_invisibility_of_the_first_light_does_not_choose_between_the_two_accounts_of_its_fate[where light=light and sun=sun and formed=formed and fromLight=fromLight and accompanies=accompanies and sunReworked=remadeSun and separateAppearance=separatelyVisible and remade=remade and conjoined=conjoined, OF assms]
  show ?thesis using h assms(2,4) by blast
qed

lemma the_three_proposals_about_a_luminous_cloud_are_excluded_by_three_different_added_premises:
  fixes vanished conjoined remade persists useful earlierForm :: "bool"
  assumes "vanished \<longrightarrow> \<not> persists"
    "persists"
    "conjoined \<longrightarrow> \<not> useful"
    "useful"
    "remade \<longrightarrow> earlierForm"
    "\<not> earlierForm"
  shows "\<not> (vanished \<or> conjoined \<or> remade)"
  using assms by blast

lemma general_illumination_on_the_first_day_can_precede_the_particular_solar_operations_of_the_fourth_without_a_second_solar_substance:
  fixes first fourth :: "'kind"
    and sunAt :: "'kind \<Rightarrow> 'person"
    and illuminates specificPowers :: "'kind \<Rightarrow> bool"
  assumes "sunAt first = sunAt fourth"
    "illuminates first \<and> \<not> specificPowers first"
    "illuminates fourth \<and> specificPowers fourth"
  shows "(sunAt first = sunAt fourth \<and> first \<noteq> fourth) \<and> (illuminates first \<and> specificPowers fourth) \<and> \<not> (\<forall> t. illuminates t \<longrightarrow> specificPowers t)"
  using assms by blast

lemma the_hemispheres_and_the_times_of_day_supply_two_different_indices_for_the_separation_of_light_and_darkness:
  fixes east west :: "'person"
    and dawn dusk :: "'kind"
    and lit :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and sunShines earthOccludes :: "bool"
  assumes "sunShines \<and> earthOccludes"
    "lit east dawn \<and> \<not> lit west dawn"
    "\<not> lit east dusk"
  shows "(sunShines \<and> earthOccludes) \<and> east \<noteq> west \<and> dawn \<noteq> dusk"
  using assms by blast

lemma the_absence_of_an_animal_beneficiary_and_of_a_natural_example_leave_the_alternating_emission_hypothesis_without_its_two_proposed_grounds:
  fixes beneficiary naturalExample justifiedByUse justifiedByPattern miraculousPossible :: "bool"
  assumes "\<not> beneficiary"
    "\<not> naturalExample"
    "justifiedByUse \<longrightarrow> beneficiary"
    "justifiedByPattern \<longrightarrow> naturalExample"
    "miraculousPossible"
  shows "(\<not> justifiedByUse \<and> \<not> justifiedByPattern) \<and> miraculousPossible"
  using assms by blast

lemma bedes_morning_boundary_and_the_distinction_between_daily_and_proper_motions_answer_different_questions_about_the_first_day:
  fixes evening dawn completion :: "'kind"
    and continues extinguished daily properCalendar :: "bool"
  assumes "completion = dawn"
    "evening \<noteq> dawn"
    "extinguished \<longrightarrow> completion = evening"
    "continues \<or> extinguished"
    "continues \<longrightarrow> daily"
    "\<not> properCalendar"
  shows "(continues \<and> \<not> extinguished) \<and> (daily \<and> \<not> properCalendar) \<and> \<not> (daily \<longrightarrow> properCalendar)"
  proof -
  note h = bedes_argument_from_the_morning_boundary_excludes_extinction_at_the_first_evening_on_his_reading[where evening=evening and dawn=dawn and completion=completion and continuesBelow=continues and extinguishedAndRemade=extinguished, OF assms(1,2,3,4)]
  show ?thesis using h assms(5,6) by blast
qed

lemma grace_at_creation_is_consistent_with_the_foreseen_darkness_of_a_later_evil_and_with_an_initial_absence_of_glory:
  fixes creation fall :: "'kind"
    and grace glory evil foreseen :: "'kind \<Rightarrow> bool"
  assumes "grace creation \<and> \<not> glory creation"
    "\<not> evil creation"
    "foreseen fall \<and> evil fall"
  shows "(grace creation \<and> \<not> glory creation \<and> \<not> evil creation) \<and> (foreseen fall \<and> evil fall \<and> creation \<noteq> fall) \<and> \<not> (\<forall> t. foreseen t \<longrightarrow> evil creation)"
  using assms by blast

end
