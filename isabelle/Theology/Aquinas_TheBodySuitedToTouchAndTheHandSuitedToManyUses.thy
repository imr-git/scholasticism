theory Aquinas_TheBodySuitedToTouchAndTheHandSuitedToManyUses
  imports Aquinas_WhatOneSubstantialFormGivesAndWhatRemainsInAMixture The_Material_Condition_The_Gift_Of_Integrity_And_The_Loss_Of_Life_Disputed
begin

lemma proportion_of_matter_to_form_would_exclude_a_mortal_body_only_if_it_required_matching_natural_incorruptibility:
  fixes soul body :: "'kind"
    and mortal :: "'kind \<Rightarrow> bool"
    and suited :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> mortal soul"
    "mortal body"
    "\<forall> f m. suited f m \<longrightarrow> (mortal f \<longleftrightarrow> mortal m)"
  shows "\<not> suited soul body \<and> soul \<noteq> body"
  using assms by metis

lemma choosing_the_most_subtle_element_would_follow_if_bodily_fitness_were_ranked_solely_by_subtlety:
  fixes fire mixture :: "'kind"
    and subtlety :: "'kind \<Rightarrow> nat"
    and best :: "'kind \<Rightarrow> bool"
  assumes "subtlety mixture < subtlety fire"
    "\<forall> x. best x \<longrightarrow> (\<forall> y. subtlety y \<le> subtlety x)"
  shows "\<not> best mixture \<and> fire \<noteq> mixture"
  using assms by (metis leD less_irrefl)

lemma different_kinds_of_organs_would_exclude_one_form_if_the_parts_were_subjects_of_the_species_determined_by_that_form:
  fixes eye hand :: "'kind"
    and typeOf :: "'kind \<Rightarrow> 'kind"
    and oneForm :: "bool"
  assumes "typeOf eye \<noteq> typeOf hand"
    "oneForm \<longrightarrow> (\<forall> x y. typeOf x = typeOf y)"
  shows "\<not> oneForm \<and> eye \<noteq> hand"
  using assms by metis

lemma lacking_fixed_covering_and_armament_counts_as_unfitness_only_if_each_perfect_receiver_needs_those_particular_endowments:
  fixes human horned :: "'kind"
    and builtInProtection equipmentOfBest :: "'kind \<Rightarrow> bool"
  assumes "\<not> builtInProtection human \<and> builtInProtection horned"
    "\<forall> x. equipmentOfBest x \<longrightarrow> builtInProtection x"
  shows "\<not> equipmentOfBest human \<and> human \<noteq> horned"
  using assms by metis

lemma aristotles_living_body_is_organic_so_a_merely_physical_body_does_not_yet_satisfy_the_definition:
  fixes animal fire :: "'kind"
    and bodily organic qualifies :: "'kind \<Rightarrow> bool"
  assumes "qualifies animal"
    "\<forall> x. qualifies x \<longrightarrow> bodily x \<and> organic x"
    "bodily fire \<and> \<not> organic fire"
  shows "(bodily animal \<and> organic animal) \<and> \<not> (\<forall> x. bodily x \<longrightarrow> qualifies x)"
  using assms by blast

lemma human_understanding_that_depends_on_learning_through_sense_requires_a_bodily_organ_with_a_mode_of_reception_suitable_for_touch:
  fixes body :: "'kind"
    and learnsFromSense requiresTouch needsMean :: "'kind \<Rightarrow> bool"
  assumes "learnsFromSense body"
    "\<forall> x. learnsFromSense x \<longrightarrow> requiresTouch x"
    "\<forall> x. requiresTouch x \<longrightarrow> needsMean x"
  shows "requiresTouch body \<and> needsMean body"
  proof -
  note h = the_human_body_is_fitted_to_knowledge_through_sense[where humanBody=body and learnsFromSense=learnsFromSense and requiresTouch=requiresTouch and needsMean=needsMean, OF assms]
  show ?thesis using h assms by blast
qed

lemma a_tactile_organ_that_must_register_both_directions_of_change_cannot_be_fixed_at_either_extreme:
  fixes organ :: "'kind"
    and level :: "'kind \<Rightarrow> nat"
    and upper :: "nat"
    and sensesColder sensesHotter :: "'kind \<Rightarrow> bool"
  assumes "sensesColder organ \<and> sensesHotter organ"
    "\<forall> part. sensesColder part \<longrightarrow> (\<exists> n. n < level part)"
    "\<forall> part. sensesHotter part \<longrightarrow> (\<exists> n. level part < n \<and> n \<le> upper)"
  shows "0 < level organ \<and> level organ < upper"
  using assms by fastforce

lemma a_claim_about_soft_flesh_and_aptitude_is_not_derived_from_the_requirements_of_tactile_reception_alone:
  fixes first second :: "'person"
    and softness touch aptitude :: "'person \<Rightarrow> nat"
  assumes "softness first < softness second"
    "\<forall> x y. softness x < softness y \<longrightarrow> touch x < touch y"
    "\<forall> x y. touch x < touch y \<longrightarrow> aptitude x < aptitude y"
  shows "touch first < touch second \<and> aptitude first < aptitude second"
  using assms by blast

lemma the_loss_of_human_bodily_immunity_at_the_fall_excludes_treating_it_as_inalienable_natural_immortality:
  fixes adam fallenSpirit :: "'kind"
    and sinned retainedImmortality naturalImmortality :: "'kind \<Rightarrow> bool"
  assumes "sinned adam \<and> \<not> retainedImmortality adam"
    "sinned fallenSpirit \<and> retainedImmortality fallenSpirit"
    "\<forall> x. naturalImmortality x \<longrightarrow> retainedImmortality x"
  shows "(\<not> naturalImmortality adam \<and> sinned fallenSpirit \<and> retainedImmortality fallenSpirit) \<and> \<not> (\<forall> x. sinned x \<longrightarrow> \<not> retainedImmortality x)"
  using assms by blast

lemma iron_is_selected_to_cut_though_its_liability_to_rust_and_blunting_is_a_material_consequence_of_that_selection:
  fixes hardness rust :: "'kind"
    and property selected :: "'kind \<Rightarrow> bool"
  assumes "property hardness \<and> property rust"
    "selected hardness"
    "\<not> selected rust"
  shows "(\<exists> f. property f \<and> selected f) \<and> \<not> (\<forall> f. property f \<longrightarrow> selected f) \<and> hardness \<noteq> rust"
  proof -
  note h = an_iron_saws_suitability_for_cutting_does_not_make_its_susceptibility_to_rust_the_purpose_for_which_its_matter_was_chosen[where propertyOfIron=property and intendedForCutting=selected and hardness=hardness and rustLiability=rust, OF assms]
  show ?thesis using h assms by metis
qed

lemma augustines_oil_beneath_water_distinguishes_a_divinely_possible_configuration_from_the_course_set_by_the_material_natures:
  fixes oilAbove oilBelow :: "'kind"
    and possible ordinary bothFluids :: "'kind \<Rightarrow> bool"
  assumes "ordinary oilAbove \<and> bothFluids oilAbove"
    "possible oilBelow \<and> bothFluids oilBelow \<and> \<not> ordinary oilBelow"
    "\<forall> x. ordinary x \<longrightarrow> possible x"
  shows "(possible oilAbove \<and> possible oilBelow \<and> oilAbove \<noteq> oilBelow) \<and> \<not> (\<forall> x. possible x \<longrightarrow> ordinary x)"
  proof -
  note h = the_power_to_suspend_heavy_water_by_miracle_does_not_identify_its_natural_mode_of_support[where exceptional=oilBelow and ordinary=oilAbove and possibleByPower=possible and naturalSupport=ordinary and waterPresent=bothFluids, OF assms(2,1)]
  show ?thesis using h assms by metis
qed

lemma extreme_fiery_activity_would_block_a_balance_required_for_touch_even_if_fire_were_the_subtlest_element:
  fixes fire balanced :: "'kind"
    and subtle fiery balancedForTouch suitable :: "'kind \<Rightarrow> bool"
  assumes "subtle fire \<and> fiery fire"
    "\<forall> x. fiery x \<longrightarrow> \<not> balancedForTouch x"
    "balancedForTouch balanced"
    "\<forall> x. suitable x \<longrightarrow> balancedForTouch x"
  shows "(subtle fire \<and> \<not> suitable fire) \<and> fire \<noteq> balanced"
  using assms by metis

lemma one_living_whole_can_have_distinctly_disposed_parts_for_acts_one_part_cannot_perform_for_the_other:
  fixes human :: "'person"
    and eye hand sight :: "'kind"
    and partOf :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and can :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "partOf eye human \<and> partOf hand human"
    "can eye sight \<and> \<not> can hand sight"
  shows "(partOf eye human \<and> partOf hand human \<and> eye \<noteq> hand) \<and> \<not> (\<forall> x y. partOf x human \<longrightarrow> partOf y human \<longrightarrow> (can x sight \<longleftrightarrow> can y sight))"
  using assms by metis

lemma a_hand_able_to_make_instruments_for_further_ends_need_not_come_equipped_with_one_inborn_instrument_for_every_end:
  fixes upper :: "nat"
    and canMake equipped :: "nat \<Rightarrow> bool"
  assumes "\<forall> n. canMake n"
    "\<forall> n. equipped n \<longrightarrow> n \<le> upper"
  shows "(\<exists> n. canMake n \<and> \<not> equipped n) \<and> \<not> (\<forall> n. canMake n \<longrightarrow> equipped n)"
  proof -
  have n: "\<not> equipped (Suc upper)" using assms(2) by auto
  show ?thesis using n assms(1) by blast
qed

end
