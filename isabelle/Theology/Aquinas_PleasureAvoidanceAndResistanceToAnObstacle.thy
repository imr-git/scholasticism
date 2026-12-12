theory Aquinas_PleasureAvoidanceAndResistanceToAnObstacle
  imports Aquinas_SensualityAsInclinationAndTheSensesOnWhichItDepends
begin

lemma white_and_black_within_sight_illustrate_one_formal_scale_but_do_not_exhaust_the_respects_under_which_harm_can_be_met:
  fixes approach avoid resist :: "'person"
    and pleasant painful :: "'kind"
    and object :: "'person \<Rightarrow> 'kind"
    and opposesObstacle :: "'person \<Rightarrow> bool"
  assumes "object approach = pleasant \<and> object avoid = painful"
    "object resist = painful"
    "opposesObstacle resist \<and> \<not> opposesObstacle avoid"
  shows "(object avoid = object resist \<and> avoid \<noteq> resist) \<and> \<not> (\<forall> p q. object p = object q \<longrightarrow> (opposesObstacle p \<longleftrightarrow> opposesObstacle q))"
  using assms by metis

lemma a_painful_defense_can_be_useful_to_an_animal_without_pleasing_its_senses:
  fixes defense :: "'kind"
    and useful pleasant pursued :: "'kind \<Rightarrow> bool"
  assumes "pursued defense"
    "useful defense \<and> \<not> pleasant defense"
  shows "(\<exists> k. pursued k \<and> useful k \<and> \<not> pleasant k) \<and> \<not> (\<forall> k. pursued k \<longrightarrow> pleasant k)"
  using assms by blast

lemma jeromes_application_of_the_three_measures_to_prudence_hatred_of_vice_and_desire_for_virtue_requires_distinct_offices_to_be_harmonized:
  fixes reason anger desire :: "'person"
    and prudence hatred longing :: "'kind"
    and office :: "'person \<Rightarrow> 'kind"
    and harmonized :: "'person \<Rightarrow> bool"
  assumes "office reason = prudence \<and> office anger = hatred \<and> office desire = longing"
    "harmonized reason \<and> harmonized anger \<and> harmonized desire"
    "hatred \<noteq> longing"
  shows "(harmonized anger \<and> harmonized desire \<and> anger \<noteq> desire) \<and> \<not> (\<forall> x y. harmonized x \<longrightarrow> harmonized y \<longrightarrow> office x = office y)"
  using assms by metis

lemma the_two_responsive_kinds_of_nonrational_appetite_do_not_exhaust_every_operation_outside_deliberate_reason:
  fixes anger desire nutrition :: "'person"
    and nonrational responsive :: "'person \<Rightarrow> bool"
  assumes "nonrational anger \<and> nonrational desire \<and> nonrational nutrition"
    "responsive anger \<and> responsive desire"
    "\<not> responsive nutrition"
  shows "(responsive anger \<and> responsive desire \<and> \<not> responsive nutrition) \<and> \<not> (\<forall> p. nonrational p \<longrightarrow> responsive p)"
  using assms by blast

lemma resistance_can_require_entering_a_difficulty_which_the_concupiscible_inclination_would_avoid:
  fixes immediate defensive :: "'person"
    and encounter :: "'kind"
    and favors :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> favors immediate encounter"
    "favors defensive encounter"
  shows "(\<not> favors immediate encounter \<and> favors defensive encounter) \<and> immediate \<noteq> defensive"
  using assms by metis

lemma a_passage_from_pain_through_anger_to_satisfaction_gives_different_starting_and_finishing_states_to_one_episode:
  fixes start middle finish :: "'kind"
    and suffering angry joy :: "'kind \<Rightarrow> bool"
    and nextStage :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "suffering start \<and> angry middle \<and> joy finish"
    "nextStage start middle \<and> nextStage middle finish"
    "\<forall> t. suffering t \<longrightarrow> \<not> joy t"
  shows "(\<exists> t. nextStage start t \<and> angry t \<and> nextStage t finish) \<and> start \<noteq> finish \<and> \<not> joy start"
  using assms by metis

lemma competition_for_food_can_put_a_defensive_action_in_the_service_of_the_underlying_appetite:
  fixes obstacle food :: "'person"
    and anger desire :: "'kind"
    and blocks :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and seeks removes :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and defends :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "blocks obstacle food"
    "seeks desire food"
    "removes anger obstacle"
    "\<forall> x y p q. blocks x y \<longrightarrow> seeks p y \<longrightarrow> removes q x \<longrightarrow> defends q p"
    "\<forall> x. \<not> blocks x x"
  shows "defends anger desire \<and> obstacle \<noteq> food"
  proof -
  note h = removing_an_obstacle_serves_the_concupiscible_end[where obstacle=obstacle and food=food and irascible=anger and concupiscible=desire and blocks=blocks and seeks=seeks and removes=removes and defends=defends, OF assms(1-4)]
  show ?thesis using h assms by metis
qed

lemma a_harmful_thing_can_be_both_avoided_as_bad_and_resisted_as_an_attacking_obstacle:
  fixes danger unopposedHarm :: "'kind"
    and harmful attacking avoided fought :: "'kind \<Rightarrow> bool"
  assumes "harmful danger \<and> attacking danger"
    "harmful unopposedHarm \<and> \<not> attacking unopposedHarm"
    "\<forall> x. harmful x \<longrightarrow> avoided x"
    "\<forall> x. fought x \<longrightarrow> attacking x"
  shows "(avoided danger \<and> avoided unopposedHarm \<and> \<not> fought unopposedHarm) \<and> \<not> (\<forall> x. avoided x \<longrightarrow> fought x)"
  using assms by blast

lemma the_internal_estimate_of_utility_supplies_an_analogy_for_defensive_appetite_beyond_immediate_pleasure:
  fixes wolf straw response :: "'kind"
    and avoids pursues harmful useful disagreeable pleasant :: "'kind \<Rightarrow> bool"
  assumes "avoids wolf \<and> harmful wolf \<and> \<not> disagreeable wolf"
    "pursues straw \<and> useful straw \<and> \<not> pleasant straw"
    "useful response \<and> \<not> pleasant response"
    "\<forall> x. x = response \<longrightarrow> useful x \<longrightarrow> pursues x"
  shows "(harmful wolf \<and> useful straw) \<and> (pursues response \<and> \<not> pleasant response) \<and> \<not> (\<forall> x. avoids x \<longrightarrow> disagreeable x)"
  proof -
  note h = the_sheep_fleeing_a_wolf_and_the_bird_collecting_straw_require_different_practical_significances_beyond_sensory_pleasantness[where wolf=wolf and straw=straw and avoids=avoids and pursues=pursues and harmful=harmful and useful=useful and disagreeable=disagreeable and pleasant=pleasant, OF assms(1-2)]
  show ?thesis using h assms by blast
qed

lemma a_choice_to_combat_what_is_hated_can_spring_from_hatred_without_identifying_the_passion_with_its_effect:
  fixes hatred struggle :: "'person"
    and concupiscible irascible :: "'kind"
    and office :: "'person \<Rightarrow> 'kind"
    and prompts :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "office hatred = concupiscible"
    "office struggle = irascible"
    "prompts hatred struggle"
    "concupiscible \<noteq> irascible"
  shows "(\<exists> a. prompts hatred a \<and> office a = irascible) \<and> office hatred \<noteq> irascible \<and> hatred \<noteq> struggle"
  using assms by metis

end
