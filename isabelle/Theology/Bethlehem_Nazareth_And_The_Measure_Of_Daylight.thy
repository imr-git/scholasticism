theory Bethlehem_Nazareth_And_The_Measure_Of_Daylight
  imports Relational_Grounds_And_The_Different_Subjects_Of_Suffering
begin

lemma the_word_going_forth_from_jerusalem_requires_a_further_identification_to_determine_the_place_of_the_words_birth:
  fixes son word :: "'p"
    and jerusalem :: "'c"
    and goesForth bornAt :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "goesForth word jerusalem"
    "word = son"
    "\<forall> p c. goesForth p c \<longrightarrow> bornAt p c"
  shows "bornAt son jerusalem"
  using assms by auto

lemma davids_place_of_birth_and_his_royal_city_can_supply_distinct_signs_for_christs_nativity_and_passion:
  fixes bethlehem jerusalem :: "'c"
    and davidBirth christsBirth davidSeat christsPassion :: "'c"
  assumes "davidBirth = bethlehem"
    "davidSeat = jerusalem"
    "christsBirth = davidBirth"
    "christsPassion = davidSeat"
    "bethlehem \<noteq> jerusalem"
  shows "(christsBirth = bethlehem \<and> christsPassion = jerusalem) \<and> christsBirth \<noteq> christsPassion"
  using assms by auto

lemma reading_nazarene_as_a_birthplace_requires_a_rule_excluding_formation_or_upbringing_as_the_source_of_the_name:
  fixes christ :: "'p"
    and nazareth :: "'c"
    and namedFrom :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and birthplace :: "'p \<Rightarrow> 'c"
  assumes "namedFrom christ nazareth"
    "\<forall> p c. namedFrom p c \<longrightarrow> birthplace p = c"
  shows "birthplace christ = nazareth"
  using assms by blast

lemma a_name_from_the_town_of_upbringing_can_fit_the_life_of_someone_born_as_a_traveler_elsewhere:
  fixes upbringing birthplace nazareth bethlehem :: "'c"
    and suppliesName :: "'c \<Rightarrow> bool"
  assumes "upbringing = nazareth"
    "birthplace = bethlehem"
    "nazareth \<noteq> bethlehem"
    "suppliesName upbringing"
  shows "suppliesName nazareth \<and> nazareth \<noteq> birthplace"
  using assms by auto

lemma privileging_the_city_best_placed_for_publicizing_faith_would_select_rome_only_if_that_advantage_decided_birthplace:
  fixes rome :: "'c"
    and widestReach fittingBirthplace :: "'c \<Rightarrow> bool"
  assumes "widestReach rome"
    "\<forall> c. widestReach c \<longrightarrow> fittingBirthplace c"
  shows "fittingBirthplace rome"
  using assms by blast

lemma choosing_an_obscure_birthplace_and_a_prominent_later_center_prevents_using_that_center_as_evidence_of_an_imperial_origin:
  fixes birthplace laterCenter :: "'c"
    and politicallyProminent :: "'c \<Rightarrow> bool"
  assumes "\<not> politicallyProminent birthplace"
    "politicallyProminent laterCenter"
  shows "birthplace \<noteq> laterCenter \<and> \<not> (politicallyProminent laterCenter \<longrightarrow> politicallyProminent birthplace)"
  using assms by auto

lemma micahs_ruler_coming_from_bethlehem_supplies_the_place_once_the_promised_ruler_is_identified:
  fixes ruler christ :: "'p"
    and bethlehem :: "'c"
    and comesFrom :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and governsIsrael :: "'p \<Rightarrow> bool"
  assumes "comesFrom ruler bethlehem \<and> governsIsrael ruler"
    "ruler = christ"
  shows "comesFrom christ bethlehem \<and> governsIsrael christ"
  using assms by auto

lemma liberation_would_exclude_birth_under_an_imperial_census_only_if_the_liberator_must_be_born_in_a_time_already_free:
  fixes census :: "'t"
    and alreadyFree fittingForLiberator :: "'t \<Rightarrow> bool"
  assumes "\<not> alreadyFree census"
    "\<forall> t. fittingForLiberator t \<longrightarrow> alreadyFree t"
  shows "\<not> fittingForLiberator census"
  using assms by blast

lemma entering_the_condition_from_which_others_are_to_be_freed_can_be_an_appropriate_starting_point_for_deliverance:
  fixes christ people :: "'p"
    and servitude freedom :: "'s"
    and enters intendsFor :: "'p \<Rightarrow> 's \<Rightarrow> bool"
  assumes "enters christ servitude"
    "intendsFor people freedom"
    "servitude \<noteq> freedom"
  shows "\<exists> a e. enters christ a \<and> intendsFor people e \<and> a \<noteq> e"
  using assms by blast

lemma israels_receipt_of_the_promises_would_exclude_herods_reign_only_if_the_recipient_and_the_ruling_power_must_coincide:
  fixes herod :: "'t"
    and nativeRule suitable :: "'t \<Rightarrow> bool"
  assumes "\<not> nativeRule herod"
    "\<forall> t. suitable t \<longrightarrow> nativeRule t"
  shows "\<not> suitable herod"
  using assms by blast

lemma the_cessation_of_the_native_scepter_can_supply_a_sign_instead_of_disqualifying_the_time_of_its_fulfillment:
  fixes herodsReign :: "'t"
    and foreign nativeScepterEnded sign :: "'t \<Rightarrow> bool"
  assumes "foreign herodsReign"
    "\<forall> t. foreign t \<longrightarrow> nativeScepterEnded t"
    "\<forall> t. nativeScepterEnded t \<longrightarrow> sign t"
  shows "sign herodsReign \<and> \<not> (\<forall> t. foreign t \<longrightarrow> \<not> sign t)"
  using assms by blast

lemma maximizing_the_amount_of_daylight_would_favor_the_long_summer_day_over_the_short_winter_day:
  fixes winter summer :: "'d"
    and duration :: "'d \<Rightarrow> nat"
  assumes "duration winter < duration summer"
  shows "\<not> (\<forall> d. duration d \<le> duration winter)"
  using assms by (metis not_less)

lemma an_increase_in_light_can_occur_at_a_day_that_is_still_shorter_than_a_summer_day:
  fixes prior winter summer :: "nat"
  assumes "prior < winter"
    "winter < summer"
  shows "(prior < winter \<and> winter < summer) \<and> \<not> (summer \<le> winter)"
  using assms by arith

lemma pauls_fullness_of_time_places_the_birth_from_a_woman_and_subjection_to_law_in_the_same_mission:
  fixes fullness :: "'t"
    and son :: "'p"
    and sentAt :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and bornOfWoman underLaw :: "'p \<Rightarrow> bool"
  assumes "sentAt son fullness \<and> bornOfWoman son \<and> underLaw son"
  shows "\<exists> p. sentAt p fullness \<and> bornOfWoman p \<and> underLaw p"
  using assms by blast

end
