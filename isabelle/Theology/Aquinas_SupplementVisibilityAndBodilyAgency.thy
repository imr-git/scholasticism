theory Aquinas_SupplementVisibilityAndBodilyAgency
  imports Aquinas_SupplementNamesFiguresAndBodilySigns Lombard_Resurrection_Memory_And_Suffrages_Arguments Lombard_Degrees_Of_Beatitude_And_Final_Will_Arguments
begin

lemma seeing_a_follower_in_gregorys_example_excludes_absolute_darkness_but_does_not_establish_clear_vision:
  fixes follower :: "'kind"
    and seen clear :: "'kind \<Rightarrow> bool"
    and light :: "bool"
  assumes "seen follower"
    "\<forall> k. seen k \<longrightarrow> light"
    "\<not> clear follower"
  shows "light \<and> \<not> clear follower"
  using assms by auto

lemma seeing_ones_own_condition_requires_light_on_the_objections_theory_of_sight:
  fixes condition :: "'kind"
    and seen afflicts :: "'kind \<Rightarrow> bool"
    and light :: "bool"
  assumes "seen condition \<and> afflicts condition"
    "\<forall> k. seen k \<longrightarrow> light"
  shows "light \<and> afflicts condition"
  using assms by auto

lemma restored_visual_capacity_entails_actual_light_only_if_the_capacity_must_be_exercised:
  fixes capacity exercise light :: "bool"
  assumes "capacity"
    "capacity \<longrightarrow> exercise"
    "exercise \<longrightarrow> light"
  shows "light"
  using assms by auto

lemma the_two_contrary_arguments_separate_the_sense_of_outer_darkness_from_the_power_attributed_to_flame:
  fixes darkness luminous hot :: "bool"
  assumes "darkness"
    "darkness \<longrightarrow> \<not> luminous"
    "hot"
  shows "hot \<and> \<not> luminous"
  using assms by auto

lemma a_dimly_seen_distressing_object_is_consistent_with_no_object_being_seen_clearly:
  fixes threat :: "'kind"
    and seen clear contrary distress :: "'kind \<Rightarrow> bool"
  assumes "seen threat"
    "\<forall> k. \<not> clear k"
    "contrary threat"
    "\<forall> k. seen k \<longrightarrow> contrary k \<longrightarrow> distress k"
  shows "(\<exists> k. seen k \<and> distress k) \<and> \<not> (\<exists> k. clear k)"
  using the_affective_effect_of_seeing_depends_on_the_object_seen[where threat=threat and seen=seen and contraryToWill=contrary and occasionsDistress=distress, OF assms(1,3,4)] assms(1,2) by blast

lemma the_joint_answer_allows_actual_sight_while_denying_complete_illumination:
  fixes objectSeen :: "'kind"
    and actual clear :: "'kind \<Rightarrow> bool"
    and light :: "bool"
  assumes "actual objectSeen \<and> \<not> clear objectSeen"
    "\<forall> k. actual k \<longrightarrow> light"
  shows "light \<and> \<not> (\<forall> k. actual k \<longrightarrow> clear k)"
  using assms by auto

lemma damascenes_denial_of_materiality_excludes_a_corporeal_substance_only_under_a_substantial_reading:
  fixes fire :: "'kind"
    and corporeal materialSubstance :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. corporeal k \<longrightarrow> materialSubstance k"
    "\<not> materialSubstance fire"
  shows "\<not> corporeal fire"
  using assms by auto

lemma a_spiritual_mode_of_presence_excludes_a_bodily_agent_only_with_a_rule_about_every_agent_at_that_place:
  fixes spirituallyPresent bodilyAgent :: "bool"
  assumes "spirituallyPresent"
    "spirituallyPresent \<longrightarrow> \<not> bodilyAgent"
  shows "\<not> bodilyAgent"
  using assms by auto

lemma two_subjects_with_the_same_bodily_disposition_and_different_deserts_cannot_receive_one_response_determined_only_by_that_disposition:
  fixes one two :: "'person"
    and constitution penalty :: "'person \<Rightarrow> nat"
  assumes "constitution one = constitution two"
    "penalty one \<noteq> penalty two"
  shows "\<not> (\<forall> x y. constitution x = constitution y \<longrightarrow> penalty x = penalty y)"
  using assms by auto

lemma gregorys_inference_from_direct_suffering_of_bodies_requires_the_correspondence_of_agent_and_patient:
  fixes fire :: "'kind"
    and actsOnBody corporeal :: "'kind \<Rightarrow> bool"
  assumes "actsOnBody fire"
    "\<forall> k. actsOnBody k \<longrightarrow> corporeal k"
  shows "corporeal fire"
  using a_literal_bodily_penalty_supplies_the_compilers_later_argument_for_corporeal_fire[where fire=fire and directlyAfflictsBodies=actsOnBody and corporeal=corporeal, OF assms] .

lemma the_worlds_participation_in_wisdom_requires_a_corporeal_dimension_on_the_proposed_reading:
  fixes worldParticipates corporealDimension fireInstrument :: "bool"
  assumes "worldParticipates"
    "worldParticipates \<longrightarrow> corporealDimension"
    "corporealDimension \<longrightarrow> fireInstrument"
  shows "corporealDimension \<and> fireInstrument"
  using assms by auto

lemma requiring_a_determinate_bodily_organ_excludes_the_dream_model_for_a_separated_soul_without_that_organ:
  fixes soul :: "'person"
    and imagining ownOrgan celestialOrgan :: "'person \<Rightarrow> bool"
  assumes "\<not> ownOrgan soul"
    "\<forall> p. imagining p \<longrightarrow> ownOrgan p"
    "celestialOrgan soul"
  shows "celestialOrgan soul \<and> \<not> imagining soul"
  using assms by auto

lemma lombards_analogy_of_embodiment_blocks_a_blanket_exclusion_without_selecting_the_mode_of_infernal_agency:
  fixes soul :: "'person"
    and livingBody :: "'kind"
    and incorporeal :: "'person \<Rightarrow> bool"
    and corporeal :: "'kind \<Rightarrow> bool"
    and boundTo :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "incorporeal soul"
    "corporeal livingBody"
    "boundTo soul livingBody"
  shows "\<not> (\<forall> s b. incorporeal s \<longrightarrow> corporeal b \<longrightarrow> \<not> boundTo s b)"
  using the_incorporeal_souls_present_relation_to_a_body_rules_out_a_blanket_impossibility_of_bodily_affection_of_a_spirit[where human=soul and livingBody=livingBody and incorporeal=incorporeal and corporeal=corporeal and boundTo=boundTo, OF assms] by blast

lemma corporeality_of_substance_can_coexist_with_an_effect_not_produced_by_material_alteration:
  fixes fire :: "'kind"
    and corporeal materiallyAlters :: "'kind \<Rightarrow> bool"
  assumes "corporeal fire"
    "\<not> materiallyAlters fire"
  shows "\<not> (\<forall> k. corporeal k \<longrightarrow> materiallyAlters k)"
  using assms by auto

lemma a_qualification_about_the_mode_of_presence_or_about_certainty_can_preserve_augustines_report_without_settling_the_substance:
  fixes modal provisional decisiveExclusion :: "bool"
  assumes "modal \<or> provisional"
    "modal \<longrightarrow> \<not> decisiveExclusion"
    "provisional \<longrightarrow> \<not> decisiveExclusion"
  shows "\<not> decisiveExclusion"
  using assms by auto

lemma an_instrument_regulated_by_a_principal_agent_can_yield_different_degrees_at_the_same_natural_disposition:
  fixes first second :: "'person"
    and disposition assigned effect :: "'person \<Rightarrow> nat"
  assumes "disposition first = disposition second"
    "assigned first \<noteq> assigned second"
    "\<forall> p. effect p = assigned p"
  shows "disposition first = disposition second \<and> effect first \<noteq> effect second"
  using assms by auto

lemma the_masters_strict_opening_and_the_supplements_qualified_darkness_differ_about_bodily_light:
  fixes present strictCase restrictedCase :: "'description" and threat :: "'object"
    and mentalBlindness bodilyLight spiritualExclusion outerInStrictSense :: "'description \<Rightarrow> bool"
    and seen clearlySeen :: "'description \<Rightarrow> 'object \<Rightarrow> bool"
    and contrary distressing :: "'object \<Rightarrow> bool"
  assumes presentDisorder: "mentalBlindness present" and daylight: "bodilyLight present"
    and incomplete: "\<not> spiritualExclusion present" and lombardsCase: "outerInStrictSense strictCase"
    and lombardsOpening: "\<forall>d. outerInStrictSense d \<longrightarrow> \<not> bodilyLight d \<and> spiritualExclusion d"
    and dim: "seen restrictedCase threat" and obscurity: "\<forall>obj. \<not> clearlySeen restrictedCase obj"
    and repugnant: "contrary threat"
    and response: "\<forall>obj. seen restrictedCase obj \<longrightarrow> contrary obj \<longrightarrow> distressing obj"
    and medium: "\<forall>obj. seen restrictedCase obj \<longrightarrow> bodilyLight restrictedCase"
  shows "(spiritualExclusion strictCase \<and> \<not> bodilyLight strictCase) \<and>
    ((\<exists>obj. seen restrictedCase obj \<and> distressing obj) \<and> \<not> (\<exists>obj. clearlySeen restrictedCase obj)) \<and>
    bodilyLight restrictedCase \<and> strictCase \<noteq> restrictedCase"
proof -
  have masterResult: "spiritualExclusion strictCase \<and> \<not> bodilyLight strictCase"
    using present_blindness_of_mind_can_coexist_with_bodily_light_and_does_not_amount_to_the_complete_exclusion_in_the_opening_answer
      [where present=present and final=strictCase and blindInMind=mentalBlindness and hasBodilyLight=bodilyLight
       and whollyOutsideDivineLight=spiritualExclusion and finalDarkness=outerInStrictSense,
       OF presentDisorder daylight incomplete lombardsCase lombardsOpening] by blast
  have answer: "(\<exists>obj. seen restrictedCase obj \<and> distressing obj) \<and> \<not> (\<exists>obj. clearlySeen restrictedCase obj)"
    by (rule a_dimly_seen_distressing_object_is_consistent_with_no_object_being_seen_clearly[where threat=threat and seen="seen restrictedCase"
      and clear="clearlySeen restrictedCase" and contrary=contrary and distress=distressing,
      OF dim obscurity repugnant response])
  have enough: "bodilyLight restrictedCase" using answer medium by blast
  show ?thesis using masterResult answer enough by auto
qed

end
