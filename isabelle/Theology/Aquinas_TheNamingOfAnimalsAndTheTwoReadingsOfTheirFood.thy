theory Aquinas_TheNamingOfAnimalsAndTheTwoReadingsOfTheirFood
  imports Aquinas_TheWidowsTwoCoinsAndThreeMeasuresOfMerit
begin

lemma the_ministry_that_brings_the_animals_to_adam_and_the_act_by_which_adam_names_them_can_have_different_agents:
  fixes angel adam :: "'agent"
    and gathering naming :: "'act"
    and performs :: "'agent \<Rightarrow> 'act \<Rightarrow> bool"
  assumes "performs angel gathering \<and> \<not> performs adam gathering"
    "performs adam naming"
  shows "(angel \<noteq> adam \<and> gathering \<noteq> naming) \<and> (\<exists> x. performs adam x) \<and> \<not> (\<forall> x. performs angel x \<longrightarrow> performs adam x)"
  using assms by blast

lemma the_wolf_and_the_sheep_supply_a_test_of_whether_joint_government_requires_mutual_peace:
  fixes wolf sheep :: "'animal"
    and subject :: "'animal \<Rightarrow> bool"
    and preys :: "'animal \<Rightarrow> 'animal \<Rightarrow> bool"
  assumes "subject wolf \<and> subject sheep"
    "preys wolf sheep"
  shows "(\<exists> x y. subject x \<and> subject y \<and> preys x y) \<and> \<not> (\<forall> x y. subject x \<longrightarrow> subject y \<longrightarrow> \<not> preys x y)"
  using assms by blast

lemma a_foreseen_need_for_food_or_transport_after_the_fall_does_not_make_that_need_the_only_possible_use_beforehand:
  fixes early later :: "'period"
    and bodily learning uses :: "'period \<Rightarrow> bool"
  assumes "\<not> bodily early \<and> learning early"
    "bodily later"
    "\<forall> p. learning p \<longrightarrow> uses p"
    "\<forall> p. bodily p \<longrightarrow> uses p"
  shows "(uses early \<and> uses later) \<and> early \<noteq> later \<and> \<not> (\<forall> p. uses p \<longrightarrow> bodily p)"
  using assms by blast

lemma a_rational_hearing_of_words_is_one_way_of_following_direction_while_an_animals_response_to_a_perceived_sign_is_another:
  fixes beast :: "'creature"
    and takesCounsel receivesSign follows :: "'creature \<Rightarrow> bool"
  assumes "\<not> takesCounsel beast \<and> receivesSign beast"
    "\<forall> x. receivesSign x \<longrightarrow> follows x"
  shows "(follows beast \<and> \<not> takesCounsel beast) \<and> \<not> (\<forall> x. follows x \<longrightarrow> takesCounsel x)"
  using assms by blast

lemma the_classes_of_fish_birds_and_land_animals_receive_one_grant_under_the_scriptural_enumeration:
  fixes fish bird land governed :: "'creature \<Rightarrow> bool"
  assumes "\<forall> x. fish x \<or> bird x \<or> land x"
    "\<forall> x. fish x \<longrightarrow> governed x"
    "\<forall> x. bird x \<longrightarrow> governed x"
    "\<forall> x. land x \<longrightarrow> governed x"
  shows "\<forall> x. governed x"
  using assms by blast

lemma a_sequence_of_natural_uses_reaches_the_human_recipient_only_given_the_principle_ordering_less_perfect_works_to_more_perfect_ones:
  fixes earth plant animal human :: "'creaturesort"
    and serves orderedTitle :: "'creaturesort \<Rightarrow> 'creaturesort \<Rightarrow> bool"
  assumes "serves earth plant \<and> serves plant animal \<and> serves animal human"
    "\<forall> x y. serves x y \<longrightarrow> orderedTitle y x"
  shows "(orderedTitle plant earth \<and> orderedTitle animal plant \<and> orderedTitle human animal) \<and> (\<exists> x. orderedTitle human x)"
  using assms by blast

lemma the_providential_order_places_animal_government_under_the_divine_image_only_with_the_mediating_rule_about_higher_creatures:
  fixes human animal :: "'creature"
    and image subjectToGod :: "'creature \<Rightarrow> bool"
    and above directs :: "'creature \<Rightarrow> 'creature \<Rightarrow> bool"
  assumes "image human"
    "\<forall> x. image x \<longrightarrow> above x animal"
    "subjectToGod human \<and> subjectToGod animal"
    "\<forall> x y. subjectToGod x \<longrightarrow> subjectToGod y \<longrightarrow> above x y \<longrightarrow> directs x y"
  shows "directs human animal \<and> subjectToGod human \<and> subjectToGod animal"
  using assms by blast

lemma the_difference_between_general_practical_reason_and_instinct_for_a_particular_act_supplies_a_third_ground_for_direction:
  fixes human brute :: "'creature"
    and universal particular :: "'creature \<Rightarrow> bool"
    and participates subject :: "'creature \<Rightarrow> 'creature \<Rightarrow> bool"
  assumes "universal human"
    "particular brute"
    "\<forall> x y. particular x \<longrightarrow> universal y \<longrightarrow> participates x y"
    "\<forall> x y. participates x y \<longrightarrow> subject x y"
  shows "subject brute human \<and> participates brute human"
  using universal_prudence_governs_participated_particular_direction[where human=human and brute=brute and universalPrudence=universal and particularInstinct=particular and participatesIn=participates and subjectTo=subject, OF assms] assms by blast

lemma the_instantaneous_gathering_of_all_animals_exceeds_the_human_power_even_when_naming_them_is_within_it:
  fixes angel adam :: "'agent"
    and instantAssembly naming :: "'act"
    and performs :: "'agent \<Rightarrow> 'act \<Rightarrow> bool"
  assumes "performs angel instantAssembly \<and> \<not> performs adam instantAssembly"
    "performs adam naming"
  shows "adam \<noteq> angel \<and> naming \<noteq> instantAssembly \<and> (\<exists> x. performs adam x)"
  using the_ministry_that_brings_the_animals_to_adam_and_the_act_by_which_adam_names_them_can_have_different_agents[where angel=angel and adam=adam and gathering=instantAssembly and naming=naming and performs=performs, OF assms] by blast

lemma whether_the_falcon_needs_flesh_distinguishes_the_glosss_universal_plant_diet_from_the_restricted_reading_ascribed_to_it:
  fixes falcon grazer :: "'animal"
    and included livesOnPlants needsFlesh :: "'animal \<Rightarrow> bool"
  assumes "included falcon \<and> included grazer"
    "needsFlesh falcon \<and> livesOnPlants grazer"
    "\<forall> x. needsFlesh x \<longrightarrow> \<not> livesOnPlants x"
  shows "(\<exists> x. included x \<and> livesOnPlants x) \<and> (\<exists> x. included x \<and> \<not> livesOnPlants x) \<and> \<not> (\<forall> x. included x \<longrightarrow> livesOnPlants x)"
  using assms by blast

lemma keeping_a_falcon_under_human_government_while_feeding_it_another_animal_separates_subjection_from_a_change_of_diet:
  fixes falcon chicken :: "'animal"
    and meal reprieve :: "'occasion"
    and governed :: "'animal \<Rightarrow> bool"
    and eats :: "'animal \<Rightarrow> 'animal \<Rightarrow> 'occasion \<Rightarrow> bool"
  assumes "governed falcon \<and> governed chicken"
    "eats falcon chicken meal \<and> \<not> eats falcon chicken reprieve"
  shows "(\<exists> x y t. governed x \<and> governed y \<and> eats x y t) \<and> meal \<noteq> reprieve \<and> \<not> (\<forall> x y. governed x \<longrightarrow> governed y \<longrightarrow> (\<forall> t. \<not> eats x y t))"
  using assms by blast

lemma the_naming_of_an_animal_can_exercise_dominion_by_experience_although_food_clothing_and_transport_are_unneeded:
  fixes food clothing transport learning :: "'use"
    and exercised bodily :: "'use \<Rightarrow> bool"
  assumes "\<not> exercised food \<and> \<not> exercised clothing \<and> \<not> exercised transport"
    "exercised learning \<and> \<not> bodily learning"
  shows "(learning \<noteq> food \<and> learning \<noteq> clothing \<and> learning \<noteq> transport) \<and> \<not> (\<forall> x. exercised x \<longrightarrow> bodily x)"
  using assms by blast

lemma cranes_following_a_leader_and_bees_following_their_ruler_supply_examples_of_direction_through_estimation:
  fixes crane bee :: "'animal"
    and follows reasons perceived :: "'animal \<Rightarrow> bool"
  assumes "perceived crane \<and> perceived bee"
    "\<forall> x. perceived x \<longrightarrow> follows x"
    "\<not> reasons crane \<and> \<not> reasons bee"
  shows "(follows crane \<and> follows bee) \<and> \<not> (\<forall> x. follows x \<longrightarrow> reasons x)"
  using a_rational_hearing_of_words_is_one_way_of_following_direction_while_an_animals_response_to_a_perceived_sign_is_another[where beast=crane and takesCounsel=reasons and receivesSign=perceived and follows=follows] assms by blast

lemma cajetans_distinction_preserves_natural_subjection_while_the_grace_of_unresisted_obedience_can_be_lost:
  fixes first fallen :: "'stage"
    and subjection obedience natureSuffices gift :: "'stage \<Rightarrow> bool"
  assumes "subjection first \<and> subjection fallen \<and> obedience first \<and> \<not> obedience fallen"
    "natureSuffices first \<longrightarrow> subjection fallen \<longrightarrow> obedience fallen"
    "\<forall> t. obedience t \<longrightarrow> natureSuffices t \<or> gift t"
  shows "(subjection fallen \<and> \<not> obedience fallen) \<and> (\<not> natureSuffices first \<and> gift first) \<and> first \<noteq> fallen"
  using loss_of_original_subordination_while_the_natural_powers_remain_excludes_an_exclusively_natural_ground_for_that_order[where first=first and fallen=fallen and naturalPowers=subjection and obedience=obedience and dueToNature=natureSuffices and gracious=gift, OF assms] assms by blast

end
