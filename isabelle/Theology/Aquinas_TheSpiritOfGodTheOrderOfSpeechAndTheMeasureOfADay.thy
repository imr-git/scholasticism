theory Aquinas_TheSpiritOfGodTheOrderOfSpeechAndTheMeasureOfADay
  imports Aquinas_TheNamesOfTheMakerAndTheGrammarOfGenesis
begin

lemma attributing_a_wind_to_god_does_not_identify_the_wind_with_god_or_ascribe_its_motion_to_him:
  fixes sender wind :: "'kind"
    and moves :: "'kind \<Rightarrow> bool"
    and sends :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "sends sender wind"
    "moves wind"
    "\<not> moves sender"
  shows "(sender \<noteq> wind \<and> sends sender wind) \<and> \<not> (\<forall> x y. sends x y \<longrightarrow> moves y \<longrightarrow> moves x)"
  using assms by metis

lemma giving_the_waters_a_capacity_for_life_and_signifying_rebirth_by_water_have_distinct_terms:
  fixes animal baptised :: "'kind"
    and throughWater naturallyAlive reborn :: "'kind \<Rightarrow> bool"
  assumes "throughWater animal \<and> naturallyAlive animal"
    "\<not> reborn animal"
    "throughWater baptised \<and> reborn baptised"
  shows "(animal \<noteq> baptised \<and> naturallyAlive animal \<and> reborn baptised) \<and> \<not> (\<forall> x. throughWater x \<longrightarrow> reborn x)"
  using assms by metis

lemma the_firmaments_two_verbal_clauses_reverse_their_relative_position_between_the_greek_and_the_hebrew_latin_order:
  fixes greekVault latinVault latinLights :: "'kind"
    and making summary :: "'kind \<Rightarrow> nat"
  assumes "summary greekVault < making greekVault"
    "making latinVault < summary latinVault"
    "summary latinLights < making latinLights"
  shows "(greekVault \<noteq> latinVault \<and> latinVault \<noteq> latinLights) \<and> \<not> (\<forall> x. summary x < making x)"
  using assms by (metis less_asym)

lemma one_work_can_be_considered_in_the_word_in_angelic_knowledge_and_in_its_own_nature_without_three_created_firmaments:
  fixes word angelic natural :: "'kind"
    and vault :: "'person"
    and intended :: "'kind \<Rightarrow> 'person"
    and rank :: "'kind \<Rightarrow> nat"
  assumes "intended word = vault \<and> intended angelic = vault \<and> intended natural = vault"
    "rank word < rank angelic \<and> rank angelic < rank natural"
  shows "(intended word = intended natural \<and> intended angelic = intended natural) \<and> word \<noteq> angelic \<and> angelic \<noteq> natural \<and> word \<noteq> natural"
  using assms by (metis less_irrefl less_trans)

lemma an_angel_may_know_the_visible_work_whose_maker_the_narration_names_as_god:
  fixes god angel :: "'person"
    and vault :: "'kind"
    and makes knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and angelic :: "'person \<Rightarrow> bool"
  assumes "makes god vault"
    "\<forall> p q w. makes p w \<longrightarrow> makes q w \<longrightarrow> p = q"
    "\<forall> p. angelic p \<longrightarrow> p \<noteq> god"
    "angelic angel"
    "knows angel vault"
  shows "(knows angel vault \<and> \<not> makes angel vault) \<and> \<not> (\<forall> p w. knows p w \<longrightarrow> makes p w)"
  proof -
  have n: "\<not> makes angel vault" using the_making_clause_excludes_a_rival_creator[where god=god and visible=vault and created=makes and angel=angelic, OF assms(1,2,3)] assms(4) by blast
  show ?thesis using n assms(5) by blast
qed

lemma the_morning_and_evening_knowledge_of_one_work_can_use_distinct_terms_without_two_temporal_parts_of_its_existence:
  fixes work :: "'kind"
    and exemplar nature :: "'person"
    and originates terminates morning evening :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "originates work exemplar"
    "terminates work nature"
    "\<forall> x f. originates x f \<longrightarrow> morning x f"
    "\<forall> x f. terminates x f \<longrightarrow> evening x f"
    "exemplar \<noteq> nature"
  shows "(morning work exemplar \<and> evening work nature) \<and> \<not> (\<forall> f g. morning work f \<longrightarrow> evening work g \<longrightarrow> f = g)"
  proof -
  note h = morning_and_evening_knowledge_of_one_creature[where x=work and exemplar=exemplar and ownNature=nature and originates=originates and terminates=terminates and morning=morning and evening=evening, OF assms(1,2,3,4)]
  show ?thesis using h assms(5) by blast
qed

lemma an_interior_evening_can_bound_daylight_without_ending_the_whole_interval_from_one_morning_to_the_next:
  fixes dawn noon evening nextDawn :: "nat"
  assumes "dawn < noon \<and> noon < evening \<and> evening < nextDawn"
  shows "(dawn < evening \<and> evening < nextDawn \<and> evening \<noteq> nextDawn) \<and> (noon \<noteq> dawn \<and> noon \<noteq> evening)"
  using assms by arith

lemma twenty_four_hours_can_measure_the_whole_day_when_daylight_and_darkness_have_unequal_lengths:
  fixes light dark :: "nat"
  assumes "light = 15 \<and> dark = 9"
  shows "light + dark = 24 \<and> light \<noteq> dark \<and> light + dark = 12 + 12"
  using assms by arith

lemma one_week_can_return_to_the_initial_day_name_without_identifying_its_first_and_eighth_occurrences:
  fixes first seventh eighth :: "'kind"
    and following :: "'kind \<Rightarrow> 'kind"
    and name :: "'kind \<Rightarrow> 'kind"
    and date :: "'kind \<Rightarrow> nat"
  assumes "following seventh = eighth"
    "name (following seventh) = name first"
    "date eighth = date first + 7"
  shows "(name eighth = name first \<and> first \<noteq> eighth) \<and> \<not> (\<forall> x y. name x = name y \<longrightarrow> x = y)"
  proof -
  note h = the_eighth_day_returns_to_the_weekly_beginning[where first=first and seventh=seventh and eighth=eighth and nextDay=following and weeklyName=name, OF assms(1,2)]
  have n: "first \<noteq> eighth" using assms(3) by auto
  show ?thesis using h n by metis
qed

end
