theory Aquinas_ImmediateAgencyAndLocation
  imports Lombard_Presence_And_Foresight_Arguments Aquinas_FiniteExtensionsAndSuccessiveMultitudes
begin

lemma reading_the_psalms_exaltation_as_spatial_exclusion_rules_out_presence_under_that_reading:
  fixes nation :: "'kind"
    and above present :: "'kind \<Rightarrow> bool"
  assumes "above nation"
    "\<forall> k. above k \<longrightarrow> \<not> present k"
  shows "\<not> (\<forall> k. present k)"
  using assms by auto

lemma if_every_instance_of_being_in_were_containment_the_uncontained_would_be_nowhere:
  fixes inThing containedBy :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. inThing k \<longrightarrow> containedBy k"
    "\<forall> k. \<not> containedBy k"
  shows "\<not> (\<exists> k. inThing k)"
  using assms by auto

lemma a_remote_effect_would_block_the_inference_from_effect_to_presence_if_the_agent_were_locally_absent:
  fixes distant :: "'kind"
    and effected present :: "'kind \<Rightarrow> bool"
  assumes "effected distant \<and> \<not> present distant"
  shows "\<not> (\<forall> k. effected k \<longrightarrow> present k)"
  using assms by auto

lemma the_objectors_reading_of_the_demon_case_supplies_one_counterexample_to_unrestricted_presence:
  fixes demon :: "'kind"
    and thing dark present :: "'kind \<Rightarrow> bool"
  assumes "thing demon"
    "dark demon"
    "\<forall> k. dark k \<longrightarrow> \<not> present k"
  shows "\<not> (\<forall> k. thing k \<longrightarrow> present k)"
  using assms by auto

lemma the_application_of_isaiah_reaches_each_recipient_under_the_rule_of_immediate_operation:
  fixes creature worksIn present :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. creature k \<longrightarrow> worksIn k"
    "\<forall> k. worksIn k \<longrightarrow> present k"
  shows "\<forall> k. creature k \<longrightarrow> present k"
  using assms by auto

lemma the_conservation_of_a_later_effect_requires_presence_at_the_later_time:
  fixes god subject :: "'kind"
    and first later :: "nat"
    and existsAt :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
    and sustains present :: "'kind \<Rightarrow> 'kind \<Rightarrow> nat \<Rightarrow> bool"
  assumes "existsAt subject first"
    "existsAt subject later"
    "first \<noteq> later"
    "\<forall> k t. existsAt k t \<longrightarrow> sustains god k t"
    "\<forall> a k t. sustains a k t \<longrightarrow> present a k t"
  shows "present god subject first \<and> present god subject later \<and> first \<noteq> later"
  using immediate_conservation_entails_presence[where god=god and being=existsAt and sustains=sustains and presentTo=present, OF assms(4,5)] assms by blast

lemma excellence_and_causal_presence_can_hold_with_respect_to_the_same_creature:
  fixes creature :: "'kind"
    and surpasses causesBeing present :: "'kind \<Rightarrow> bool"
  assumes "surpasses creature"
    "causesBeing creature"
    "\<forall> k. causesBeing k \<longrightarrow> present k"
  shows "(surpasses creature \<and> present creature) \<and> \<not> (\<forall> k. surpasses k \<longrightarrow> \<not> present k)"
  using assms by auto

lemma the_analogy_with_the_soul_reverses_the_containment_relation:
  fixes soul body :: "'kind"
    and actsIn contains :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "actsIn soul body"
    "contains soul body \<and> \<not> contains body soul"
  shows "\<not> (\<forall> x y. actsIn x y \<longrightarrow> contains y x) \<and> contains soul body"
  using assms by auto

lemma distance_from_an_active_cause_requires_a_medium_while_dissimilarity_can_remain:
  fixes x :: "'kind"
    and agentDistant viaMedium dissimilar :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. agentDistant k \<longrightarrow> viaMedium k"
    "\<not> viaMedium x"
    "dissimilar x"
  shows "\<not> agentDistant x \<and> dissimilar x"
  using assms by auto

lemma causing_a_nature_does_not_entail_causing_its_disorder:
  fixes nature disorder :: "'kind"
    and caused :: "'kind \<Rightarrow> bool"
  assumes "caused nature"
    "\<not> caused disorder"
  shows "nature \<noteq> disorder \<and> (\<exists> k. \<not> caused k)"
  using assms by auto

lemma boethiuss_restriction_on_bodily_location_blocks_ubiquity_only_on_a_dimensional_reading:
  fixes site :: "'kind"
    and dimensional present :: "'kind \<Rightarrow> bool"
  assumes "\<not> dimensional site"
    "\<forall> k. present k \<longrightarrow> dimensional k"
  shows "\<not> (\<forall> k. present k)"
  using assms by auto

lemma one_fixed_coordinate_precludes_two_distinct_locations_only_for_an_indivisible_with_that_coordinate:
  fixes here there coordinate :: "'kind"
    and present :: "'kind \<Rightarrow> bool"
  assumes "here \<noteq> there"
    "\<forall> p. present p \<longrightarrow> p = coordinate"
  shows "\<not> (present here \<and> present there)"
  using assms by auto

lemma exhaustion_of_a_things_quantity_at_one_place_excludes_another_place_under_the_objectors_assumption:
  fixes here there :: "'kind"
    and whole present :: "'kind \<Rightarrow> bool"
  assumes "whole here"
    "there \<noteq> here"
    "\<forall> h k. whole h \<longrightarrow> present k \<longrightarrow> k = h"
  shows "\<not> (\<forall> k. present k)"
  using assms by auto

lemma jeremiahs_heaven_and_earth_cover_every_place_only_with_the_intended_exhaustive_reading:
  fixes heaven earth filled :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. heaven p \<or> earth p"
    "\<forall> p. heaven p \<longrightarrow> filled p"
    "\<forall> p. earth p \<longrightarrow> filled p"
  shows "\<forall> p. filled p"
  using assms by auto

lemma sustaining_a_created_place_and_occupying_it_as_a_body_have_distinct_conditions:
  fixes site :: "'kind"
    and existsHere sustained occupied :: "'kind \<Rightarrow> bool"
  assumes "\<forall> k. existsHere k"
    "\<forall> k. existsHere k \<longrightarrow> sustained k"
    "\<not> occupied site"
  shows "(\<forall> k. sustained k) \<and> \<not> (\<forall> k. sustained k \<longrightarrow> occupied k)"
  using the_reported_causal_reading_of_ubiquity_distinguishes_sustaining_each_place_from_occupying_it[where unoccupied=site and placeExists=existsHere and sustains=sustained and occupies=occupied, OF assms] .

lemma effective_contact_with_a_place_can_obtain_without_dimensional_contact:
  fixes place :: "'kind"
    and effective dimensional :: "'kind \<Rightarrow> bool"
  assumes "effective place"
    "\<not> dimensional place"
  shows "\<not> (\<forall> p. effective p \<longrightarrow> dimensional p)"
  using assms by auto

lemma a_two_place_range_of_power_needs_no_single_coordinate_of_a_point:
  fixes here there :: "'kind"
    and reaches :: "'kind \<Rightarrow> bool"
  assumes "reaches here"
    "reaches there"
    "here \<noteq> there"
  shows "\<not> (\<exists> coordinate. \<forall> p. reaches p \<longrightarrow> p = coordinate)"
  using assms by auto

lemma the_complete_character_of_whiteness_can_belong_to_each_part_without_the_entire_whitened_extent_fitting_in_each:
  fixes part :: "'kind"
    and exhibits containsAll :: "'kind \<Rightarrow> bool"
  assumes "exhibits part"
    "\<not> containsAll part"
  shows "\<exists> p. exhibits p \<and> \<not> containsAll p"
  using assms by auto

end
