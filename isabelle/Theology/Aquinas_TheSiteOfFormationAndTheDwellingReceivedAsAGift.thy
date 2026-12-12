theory Aquinas_TheSiteOfFormationAndTheDwellingReceivedAsAGift
  imports Aquinas_KeepingTheGardenAndTheAgentWhoCultivates
begin

lemma an_angels_creation_in_a_fitting_dwelling_does_not_universalize_the_relation_between_initial_and_fitting_location:
  fixes angel human :: "'creature"
    and heaven garden :: "'site"
    and born residence :: "'creature \<Rightarrow> 'site"
    and fitting :: "'creature \<Rightarrow> 'site \<Rightarrow> bool"
  assumes "born angel = heaven \<and> residence angel = heaven"
    "fitting human garden"
    "residence human = garden"
    "born human \<noteq> garden"
  shows "born angel = residence angel \<and> (fitting human garden \<and> born human \<noteq> residence human) \<and> \<not> (\<forall> p s. fitting p s \<longrightarrow> born p = s)"
  using assms by auto

lemma fish_and_land_animals_supply_two_matching_examples_of_generation_and_habitation_without_exhausting_all_cases:
  fixes fish walker human :: "'living"
    and waters earth :: "'site"
    and formed preserved :: "'living \<Rightarrow> 'site"
  assumes "formed fish = waters \<and> preserved fish = waters"
    "formed walker = earth \<and> preserved walker = earth"
    "formed human \<noteq> preserved human"
  shows "(formed fish = preserved fish \<and> formed walker = preserved walker) \<and> \<not> (\<forall> x. formed x = preserved x)"
  using assms by auto

lemma a_later_formation_in_the_garden_refutes_a_universal_rank_rule_if_a_person_of_the_higher_claimed_rank_was_formed_elsewhere:
  fixes adam eve :: "'person"
    and rank :: "'person \<Rightarrow> nat"
    and formedIn :: "'person \<Rightarrow> bool"
  assumes "rank eve < rank adam"
    "formedIn eve"
    "\<not> formedIn adam"
  shows "(formedIn eve \<and> \<not> formedIn adam) \<and> \<not> (\<forall> x y. rank x < rank y \<longrightarrow> formedIn x \<longrightarrow> formedIn y)"
  using assms by blast

lemma the_narrated_act_of_taking_and_placing_supports_two_locations_when_it_is_read_as_an_actual_transfer:
  fixes origin departure garden :: "'site"
    and move :: "'site \<Rightarrow> 'site \<Rightarrow> bool"
  assumes "origin = departure"
    "move departure garden"
    "\<forall> x y. move x y \<longrightarrow> x \<noteq> y"
  shows "origin \<noteq> garden \<and> move origin garden"
  using assms by auto

lemma the_same_person_can_receive_an_incorruptible_condition_and_a_dwelling_suited_to_it_without_either_belonging_to_the_place_of_formation:
  fixes adam :: "'person"
    and obeys endowed preserved dissoluble madeOutside laterPlaced given native :: "'person \<Rightarrow> bool"
  assumes "obeys adam"
    "endowed adam"
    "dissoluble adam"
    "\<forall> p. obeys p \<longrightarrow> endowed p \<longrightarrow> preserved p"
    "madeOutside adam"
    "laterPlaced adam"
    "\<forall> p. laterPlaced p \<longrightarrow> given p"
    "\<forall> p. madeOutside p \<longrightarrow> \<not> native p"
  shows "(preserved adam \<and> dissoluble adam) \<and> (given adam \<and> \<not> native adam) \<and> \<not> (\<forall> p. preserved p \<longrightarrow> \<not> dissoluble p)"
  using the_single_reply_to_the_first_two_objections_leaves_intrinsic_mortality_in_place_under_an_extrinsic_preservation[where adam=adam and obedient=obeys and endowed=endowed and preserved=preserved and dissoluble=dissoluble, OF assms(1,2,3,4)] placement_after_creation_signifies_a_bestowed_good[where person=adam and madeOutside=madeOutside and laterPlaced=laterPlaced and grantedDwelling=given and belongsByOriginalLocation=native, OF assms(5,6,7,8)] by blast

lemma the_two_transfers_from_formation_to_the_garden_and_from_the_garden_to_heaven_have_different_conditions:
  fixes outside garden heaven :: "'site"
    and atFirst laterIfBlessed :: "'site \<Rightarrow> bool"
  assumes "atFirst garden"
    "\<not> atFirst heaven"
    "laterIfBlessed heaven"
    "outside \<noteq> garden"
  shows "(atFirst garden \<and> laterIfBlessed heaven) \<and> (outside \<noteq> garden \<and> garden \<noteq> heaven) \<and> \<not> (\<forall> s. laterIfBlessed s \<longrightarrow> atFirst s)"
  using assms by blast

lemma the_natural_fitness_of_the_angels_first_home_does_not_supply_the_missing_natural_fitness_premise_for_the_human_garden:
  fixes angel human :: "'being"
    and natural suitable createdThere :: "'being \<Rightarrow> bool"
  assumes "natural angel"
    "\<forall> x. natural x \<longrightarrow> suitable x \<and> createdThere x"
    "suitable human \<and> \<not> createdThere human"
  shows "(suitable angel \<and> createdThere angel) \<and> \<not> natural human \<and> \<not> (\<forall> x. suitable x \<longrightarrow> createdThere x)"
  using assms by blast

lemma generation_in_the_element_a_creature_needs_by_nature_leaves_room_for_a_distinct_place_suited_to_a_bestowed_condition:
  fixes fish human :: "'being"
    and native suitable formedThere :: "'being \<Rightarrow> bool"
  assumes "native fish"
    "\<forall> x. native x \<longrightarrow> suitable x \<and> formedThere x"
    "suitable human \<and> \<not> formedThere human"
  shows "(suitable fish \<and> formedThere fish) \<and> \<not> native human \<and> \<not> (\<forall> x. suitable x \<longrightarrow> formedThere x)"
  using the_natural_fitness_of_the_angels_first_home_does_not_supply_the_missing_natural_fitness_premise_for_the_human_garden[where angel=fish and human=human and natural=native and suitable=suitable and createdThere=formedThere, OF assms] by blast

lemma the_location_of_the_person_from_whom_a_body_is_formed_explains_later_formation_in_the_garden_without_an_ordering_of_personal_rank:
  fixes adam eve child :: "'person"
    and garden :: "'site"
    and sourcePlace formed :: "'person \<Rightarrow> 'site"
    and derives :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "derives eve adam"
    "derives child adam"
    "sourcePlace adam = garden"
    "\<forall> p q. derives p q \<longrightarrow> formed p = sourcePlace q"
  shows "(formed eve = garden \<and> formed child = garden) \<and> formed eve = formed child"
  using assms by auto

end
