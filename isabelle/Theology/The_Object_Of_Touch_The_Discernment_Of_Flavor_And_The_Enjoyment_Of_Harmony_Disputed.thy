theory The_Object_Of_Touch_The_Discernment_Of_Flavor_And_The_Enjoyment_Of_Harmony_Disputed
  imports Moral_Delight Natural_Inclination_Complete_Temperance_And_The_Primary_Passions_Of_Moderation_Disputed
begin

lemma augustines_warning_about_varied_attractions_proves_a_broad_need_for_moderation_but_requires_a_further_premise_to_fix_the_special_matter:
  fixes drawsFromLaw requiresMeasure belongsToSpecialMatter :: "'a \<Rightarrow> bool"
    and wealth :: "'a"
  assumes "drawsFromLaw wealth"
    "\<forall> a. drawsFromLaw a \<longrightarrow> requiresMeasure a"
    "\<forall> a. requiresMeasure a \<longrightarrow> belongsToSpecialMatter a"
  shows "belongsToSpecialMatter wealth"
  using assms by blast

lemma aristotles_description_of_the_person_seeking_modest_honor_uses_a_sense_of_measured_which_can_leave_tactile_pleasure_out:
  fixes measuredExternalClaim tactilePleasure :: "'a \<Rightarrow> bool"
    and modestHonor :: "'a"
  assumes "measuredExternalClaim modestHonor"
    "\<not> tactilePleasure modestHonor"
  shows "\<not> (\<forall> a. measuredExternalClaim a \<longrightarrow> tactilePleasure a)"
  using assms by blast

lemma belonging_to_one_sensory_genus_gives_equal_priority_only_when_no_relevant_formal_differences_are_allowed:
  fixes preferred :: "'r \<Rightarrow> 'f \<Rightarrow> 'f \<Rightarrow> bool"
    and sight touch :: "'f"
    and knowledge preservation :: "'r"
  assumes "preferred knowledge sight touch"
    "preferred preservation touch sight"
    "\<forall> r x y. preferred r x y \<longrightarrow> \<not> preferred r y x"
  shows "knowledge \<noteq> preservation"
  by (rule sight_and_touch_under_distinct_aspects[where sight=sight and touch=touch and knowledge=knowledge and survival=preservation and preferred=preferred]) (use assms in auto)+

lemma the_example_of_knowledge_in_genesis_can_identify_a_disordered_choice_of_knowledge_without_making_intellectual_delight_the_strongest_sensory_attraction:
  fixes chosenOutOfOrder greatestSensoryPull specialMatter :: "'a \<Rightarrow> bool"
    and pursuitOfKnowledge :: "'a"
  assumes "chosenOutOfOrder pursuitOfKnowledge"
    "\<forall> a. chosenOutOfOrder a \<longrightarrow> greatestSensoryPull a"
    "\<forall> a. greatestSensoryPull a \<longrightarrow> specialMatter a"
  shows "specialMatter pursuitOfKnowledge"
  using assms by blast

lemma a_tactile_game_outside_the_relevant_use_refutes_an_unrestricted_identification_of_touch_with_temperances_matter:
  fixes tactile principalMatter :: "'a \<Rightarrow> bool"
    and pastime :: "'a"
  assumes "tactile pastime"
    "\<not> principalMatter pastime"
  shows "\<not> (\<forall> a. tactile a \<longrightarrow> principalMatter a)"
  using assms by blast

lemma aristotles_reference_to_touch_is_grounded_in_the_pleasures_attending_individual_and_specific_preservation:
  fixes preserves principalBodilyEnjoyment involvesTouch :: "'a \<Rightarrow> bool"
    and nourishment :: "'a"
  assumes "preserves nourishment"
    "\<forall> a. preserves a \<longrightarrow> principalBodilyEnjoyment a"
    "\<forall> a. principalBodilyEnjoyment a \<longrightarrow> involvesTouch a"
  shows "involvesTouch nourishment"
  by (rule pleasures_attending_preservation_identify_temperances_principal_sensory_matter[where useOfFood=nourishment and preservesIndividualOrSpecies=preserves and chiefEmbodiedPleasure=principalBodilyEnjoyment and involvesTouch=involvesTouch]) (use assms in auto)+

lemma a_person_who_can_restrain_the_strongest_attraction_may_thereby_restrain_a_lesser_one_under_a_capacity_comparison:
  fixes restrains :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and stronger :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'p"
    and strong lesser :: "'g"
  assumes "restrains person strong"
    "stronger strong lesser"
    "\<forall> p a b. stronger a b \<longrightarrow> restrains p a \<longrightarrow> restrains p b"
  shows "restrains person lesser"
  using assms by blast

lemma the_measure_of_an_external_claim_according_to_desert_can_hold_independently_of_any_judgment_of_tactile_pleasure:
  fixes claim desert :: "nat"
  assumes "claim = desert"
  shows "\<not> claim < desert \<and> \<not> desert < claim"
  by (rule agreement_with_measure[THEN iffD1, OF assms])

lemma enjoying_a_sound_for_its_harmony_and_enjoying_a_sensory_sign_of_food_give_different_relations_to_nourishment:
  fixes auditory refersToFood :: "'a \<Rightarrow> bool"
    and harmony soundOfFood :: "'a"
  assumes "auditory harmony \<and> \<not> refersToFood harmony"
    "auditory soundOfFood \<and> refersToFood soundOfFood"
  shows "(\<exists> a. auditory a \<and> \<not> refersToFood a) \<and> (\<exists> a. auditory a \<and> refersToFood a)"
  using assms by blast

lemma intellectual_delight_can_rank_higher_in_itself_while_a_sensible_delight_moves_bodily_appetite_more_vehemently:
  fixes greaterInItself strongerInSense :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
    and intellect sensation :: "'f"
  assumes "greaterInItself intellect sensation"
    "strongerInSense sensation intellect"
    "\<forall> x y. strongerInSense x y \<longrightarrow> \<not> strongerInSense y x"
  shows "\<not> (\<forall> x y. greaterInItself x y \<longrightarrow> strongerInSense x y)"
  using assms by blast

lemma the_relation_of_touch_to_preservation_prevents_every_instance_of_contact_from_becoming_a_primary_object_of_temperance:
  fixes tactile preserving principal :: "'a \<Rightarrow> bool"
    and play :: "'a"
  assumes "tactile play"
    "\<not> preserving play"
    "\<forall> a. principal a \<longrightarrow> preserving a"
  shows "\<exists> a. tactile a \<and> \<not> principal a"
  using assms by blast

lemma the_necessity_of_food_does_not_identify_the_determination_of_flavor_with_the_whole_use_of_nourishment:
  fixes involvedInFood principalForNourishment :: "'f \<Rightarrow> bool"
    and taste :: "'f"
  assumes "involvedInFood taste"
    "\<forall> f. involvedInFood f \<longrightarrow> principalForNourishment f"
  shows "principalForNourishment taste"
  using assms by blast

lemma the_pleasure_of_flavor_does_not_marginalize_the_pleasure_intrinsic_to_foods_use_unless_taste_exhausts_enjoyment:
  fixes intrinsicToUse enjoymentOfFlavor :: "'a \<Rightarrow> bool"
    and useOfFood :: "'a"
  assumes "intrinsicToUse useOfFood"
    "\<forall> a. intrinsicToUse a \<longrightarrow> enjoymentOfFlavor a"
  shows "enjoymentOfFlavor useOfFood"
  using assms by blast

lemma linking_delicacy_with_elaborate_flavor_does_not_exclude_the_distinction_between_an_occasion_and_a_primary_object:
  fixes occasionsDelicacy primaryObject :: "'a \<Rightarrow> bool"
    and flavor :: "'a"
  assumes "occasionsDelicacy flavor"
    "\<forall> a. occasionsDelicacy a \<longrightarrow> primaryObject a"
  shows "primaryObject flavor"
  using assms by blast

lemma aristotles_limited_role_for_taste_allows_a_quality_of_food_to_matter_indirectly_while_its_use_remains_primary:
  fixes contributes indirectlyRelated principalUse :: "'a \<Rightarrow> bool"
    and flavor :: "'a"
  assumes "contributes flavor"
    "\<forall> a. contributes a \<longrightarrow> indirectlyRelated a"
    "\<not> principalUse flavor"
  shows "\<exists> a. indirectlyRelated a \<and> \<not> principalUse a"
  by (rule another_senses_contribution_to_nourishment_connects_it_indirectly_with_temperance[where aroma=flavor and assistsUseOfFood=contributes and indirectlyRelated=indirectlyRelated and principalUse=principalUse]) (use assms in auto)+

lemma discriminating_flavors_can_guide_food_choice_through_a_sign_of_suitable_nourishment:
  fixes signalsSuitability canGuideSelection assistsUse :: "'a \<Rightarrow> bool"
    and flavor :: "'a"
  assumes "signalsSuitability flavor"
    "\<forall> a. signalsSuitability a \<longrightarrow> canGuideSelection a"
    "\<forall> a. canGuideSelection a \<longrightarrow> assistsUse a"
  shows "assistsUse flavor"
  using assms by blast

lemma an_additional_pleasure_of_flavor_need_not_be_the_same_as_the_enjoyment_attending_the_use_of_food_itself:
  fixes enjoysUse enjoysSpecialFlavor :: "'a \<Rightarrow> bool"
    and plainMeal :: "'a"
  assumes "enjoysUse plainMeal"
    "\<not> enjoysSpecialFlavor plainMeal"
  shows "\<not> (\<forall> a. enjoysUse a \<longrightarrow> enjoysSpecialFlavor a)"
  using assms by blast

lemma primary_attention_to_the_food_and_secondary_attention_to_its_preparation_can_characterize_one_case_of_delicacy:
  fixes chiefFocus refinement :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and meal :: "'a"
    and food flavor :: "'g"
  assumes "chiefFocus meal food"
    "refinement meal flavor"
    "food \<noteq> flavor"
  shows "\<exists> a x y. chiefFocus a x \<and> refinement a y \<and> x \<noteq> y"
  using assms by blast

end
