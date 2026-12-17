theory The_Calendars_Of_Passover_And_The_Place_Of_The_Offering
  imports Lombard_Resurrection_Memory_And_Suffrages_Arguments The_Subject_Of_Suffering_And_The_Power_Of_Fruition
begin

lemma the_next_day_of_the_passion_and_the_date_of_the_lamb_challenge_an_exact_date_identity:
  fixes meal lamb passion :: "'d"
  assumes "meal = lamb"
    "passion \<noteq> meal"
  shows "passion \<noteq> lamb"
  using assms by metis

lemma the_same_evening_can_precede_a_festive_day_by_one_reckoning_and_begin_its_observance_by_another:
  fixes meal :: "'t"
    and beforeFestiveDay partOfObservance :: "'t \<Rightarrow> bool"
    and isPrecedingEvening :: "'t \<Rightarrow> bool"
  assumes "isPrecedingEvening meal"
    "\<forall> t. isPrecedingEvening t \<longrightarrow> beforeFestiveDay t"
    "\<forall> t. isPrecedingEvening t \<longrightarrow> partOfObservance t"
  shows "(beforeFestiveDay meal \<and> partOfObservance meal) \<and> \<not> (\<forall> t. beforeFestiveDay t \<longrightarrow> \<not> partOfObservance t)"
  using assms by blast

lemma one_timestamp_cannot_be_both_the_third_hour_and_the_sixth_hour_under_a_single_reckoning:
  fixes hour :: "'t"
    and third sixth :: "'t"
    and distinctHours :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "hour = third"
    "distinctHours third sixth"
    "\<forall> a b. distinctHours a b \<longrightarrow> a \<noteq> b"
  shows "hour \<noteq> sixth"
  using assms by metis

lemma different_stages_of_the_account_can_carry_different_hour_references_without_two_dates_for_one_stage:
  fixes demand handover :: "'e"
    and third nearSixth :: "'t"
    and time :: "'e \<Rightarrow> 't"
  assumes "time demand = third"
    "time handover = nearSixth"
    "third \<noteq> nearSixth"
  shows "demand \<noteq> handover"
  using assms by metis

lemma taking_the_suns_greatest_annual_height_as_the_only_correspondence_would_exclude_the_equinox:
  fixes spring :: "'t"
    and atMaximum fits :: "'t \<Rightarrow> bool"
  assumes "\<not> atMaximum spring"
    "\<forall> t. fits t \<longrightarrow> atMaximum t"
  shows "\<not> fits spring"
  using assms by blast

lemma a_season_of_growing_light_and_the_season_signifying_full_light_can_correspond_to_different_advents:
  fixes spring summer :: "'s"
    and first second :: "'a"
    and figures :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "figures spring first"
    "figures summer second"
    "first \<noteq> second"
  shows "(\<exists> s. figures s first) \<and> (\<exists> s. figures s second) \<and> \<not> (\<forall> s t a b. figures s a \<longrightarrow> figures t b \<longrightarrow> a = b)"
  using assms by blast

lemma assigning_more_earthly_time_to_a_light_would_favor_a_longer_life_on_that_single_measure:
  fixes later earlier :: "'t"
    and longerPresence longerBenefit preferable :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "longerPresence later earlier"
    "\<forall> a b. longerPresence a b \<longrightarrow> longerBenefit a b"
    "\<forall> a b. longerBenefit a b \<longrightarrow> preferable a b"
  shows "preferable later earlier"
  using assms by blast

lemma taking_christs_mature_age_as_an_exemplar_does_not_require_every_restored_body_to_share_his_stature:
  fixes christ another :: "'p"
    and age ownMeasure restoredMeasure :: "'p \<Rightarrow> nat"
  assumes "age christ = age another"
    "\<forall> p. restoredMeasure p = ownMeasure p"
    "ownMeasure christ \<noteq> ownMeasure another"
  shows "(age christ = age another \<and> restoredMeasure christ \<noteq> restoredMeasure another) \<and> \<not> (\<forall> a b. age a = age b \<longrightarrow> restoredMeasure a = restoredMeasure b)"
proof -
  have master: "age christ = age another \<and> restoredMeasure christ \<noteq> restoredMeasure another" by (rule a_common_mature_age_is_consistent_with_distinct_bodily_measures[where one=christ and another=another and age=age and ownMeasure=ownMeasure and restoredMeasure=restoredMeasure, OF assms(1-3)])
  then show ?thesis by blast
qed

lemma an_hour_announced_as_not_yet_come_at_one_event_can_have_come_at_a_later_event:
  fixes cana supper :: "'t"
    and appointedHourCome :: "'t \<Rightarrow> bool"
  assumes "\<not> appointedHourCome cana"
    "appointedHourCome supper"
  shows "cana \<noteq> supper \<and> (\<exists> t. appointedHourCome t)"
  using assms by blast

lemma requiring_the_place_of_suffering_to_be_one_of_the_places_of_origin_would_exclude_jerusalem:
  fixes jerusalem nazareth bethlehem :: "'l"
    and fits :: "'l \<Rightarrow> bool"
  assumes "jerusalem \<noteq> nazareth \<and> jerusalem \<noteq> bethlehem"
    "\<forall> l. fits l \<longrightarrow> l = nazareth \<or> l = bethlehem"
  shows "\<not> fits jerusalem"
  using assms by blast

lemma a_city_may_be_chosen_in_relation_to_sacrifice_while_another_was_chosen_for_birth:
  fixes jerusalem bethlehem :: "'l"
    and passion birth :: "'e"
    and fits :: "'l \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "fits jerusalem passion"
    "fits bethlehem birth"
    "jerusalem \<noteq> bethlehem"
  shows "(\<exists> l. fits l passion) \<and> (\<exists> l. fits l birth) \<and> \<not> (\<forall> a b. fits a passion \<longrightarrow> fits b birth \<longrightarrow> a = b)"
  using assms by blast

lemma locating_every_stage_of_a_sacrifice_at_its_sanctuary_would_conflict_with_the_outside_gate_reference:
  fixes passion :: "'e"
    and inside outside :: "'e \<Rightarrow> bool"
  assumes "inside passion"
    "\<forall> e. inside e \<longrightarrow> \<not> outside e"
  shows "\<not> outside passion"
  using assms by blast

lemma leviticus_and_hebrews_distinguish_the_interior_and_exterior_stages_of_one_offering:
  fixes blood body :: "'e"
    and stage inside outside :: "'e \<Rightarrow> bool"
  assumes "stage blood \<and> inside blood"
    "stage body \<and> outside body"
    "\<forall> e. outside e \<longrightarrow> \<not> inside e"
  shows "(\<exists> e. stage e \<and> inside e) \<and> (\<exists> e. stage e \<and> outside e) \<and> \<not> (\<forall> e. stage e \<longrightarrow> inside e)"
  using assms by blast

lemma the_hebron_argument_requires_reading_the_named_great_man_as_adam_and_a_rule_of_geographical_matching:
  fixes hebron jerusalem :: "'l"
    and adamsTomb placeOfRemedy :: "'l \<Rightarrow> bool"
  assumes "adamsTomb hebron"
    "\<forall> l. adamsTomb l \<longrightarrow> l = hebron"
    "\<forall> l. placeOfRemedy l \<longrightarrow> adamsTomb l"
    "jerusalem \<noteq> hebron"
  shows "(\<exists> l. adamsTomb l) \<and> \<not> placeOfRemedy jerusalem"
  using assms by blast

lemma a_remedy_extending_beyond_adams_personal_fault_cannot_be_adequately_explained_by_that_fault_alone:
  fixes adam another :: "'p"
    and benefits :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. benefits p"
    "another \<noteq> adam"
  shows "(benefits adam \<and> benefits another) \<and> \<not> (\<forall> p. benefits p \<longrightarrow> p = adam)"
  using assms by blast

lemma lukes_saying_concerning_the_prophet_has_a_conditional_geographic_consequence:
  fixes christ :: "'p"
    and diesAsProphet outside :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. diesAsProphet p \<longrightarrow> \<not> outside p"
    "diesAsProphet christ"
  shows "\<not> outside christ"
  using assms by blast

end
