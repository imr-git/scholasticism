theory Aquinas_ACommonHumanRootKinshipAndTheFourReasonsForTheFirstUnion
  imports Aquinas_TheEndsOfGenerationAndTheTwoSensesOfSubjection Lombard_Rib_And_Immortality_Arguments
begin

lemma a_feature_common_to_animals_does_not_make_every_other_ground_for_their_manner_of_origin_common:
  fixes human beast :: "'species"
    and sexual sharedHousehold :: "'species \<Rightarrow> bool"
  assumes "sexual human \<and> sexual beast"
    "sharedHousehold human \<and> \<not> sharedHousehold beast"
  shows "human \<noteq> beast \<and> \<not> (\<forall> x y. sexual x \<longrightarrow> sexual y \<longrightarrow> (sharedHousehold x \<longleftrightarrow> sharedHousehold y))"
  using assms by blast

lemma two_members_of_one_species_can_have_different_immediate_material_sources_even_when_the_same_general_kind_of_matter_enters_both:
  fixes adam eve :: "'person"
    and clay rib :: "'matter"
    and material :: "'person \<Rightarrow> 'matter"
    and sort :: "'matter \<Rightarrow> 'classtag"
  assumes "material adam = clay"
    "material eve = rib"
    "clay \<noteq> rib"
    "sort clay = sort rib"
  shows "sort (material adam) = sort (material eve) \<and> material adam \<noteq> material eve"
  using assms by metis

lemma the_levitical_rule_forbidding_a_close_relative_needs_a_premise_identifying_the_relationship_as_one_of_the_forbidden_kinds:
  fixes family firstPair :: "'pair"
    and bodilyOrigin prohibited :: "'pair \<Rightarrow> bool"
  assumes "bodilyOrigin family \<and> prohibited family"
    "bodilyOrigin firstPair \<and> \<not> prohibited firstPair"
  shows "(\<exists> p. bodilyOrigin p \<and> prohibited p) \<and> \<not> (\<forall> p. bodilyOrigin p \<longrightarrow> prohibited p)"
  using assms by blast

lemma the_vulgate_description_of_the_helper_and_her_source_is_directional:
  fixes adam eve :: "'person"
    and takenFrom helps :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "takenFrom eve adam \<and> helps eve adam"
    "\<forall> x y. takenFrom x y \<longrightarrow> \<not> takenFrom y x"
  shows "(helps eve adam \<and> \<not> takenFrom adam eve) \<and> eve \<noteq> adam"
  using assms by metis

lemma the_single_human_root_of_the_lineage_in_acts_is_himself_a_recipient_of_divine_creation:
  fixes god adam eve :: "'person"
    and human :: "'person \<Rightarrow> bool"
    and lineage creates :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "human adam"
    "lineage adam adam"
    "lineage eve adam"
    "\<forall> p. human p \<longrightarrow> p = adam \<or> p = eve \<or> lineage p adam \<or> lineage p eve"
    "\<forall> p q r. lineage p q \<longrightarrow> lineage q r \<longrightarrow> lineage p r"
    "\<forall> p. lineage adam p \<longrightarrow> p = adam"
    "creates god adam"
    "\<not> creates adam adam"
  shows "((\<forall> p. human p \<longrightarrow> lineage p adam) \<and> (\<forall> p. (\<forall> x. human x \<longrightarrow> lineage x p) \<longrightarrow> p = adam)) \<and> god \<noteq> adam"
  using the_first_couple_and_their_posterity_have_one_human_root_on_the_masters_reading_of_genesis[where adam=adam and eve=eve and human=human and lineage=lineage, OF assms(1-6)] assms(7,8) by metis

lemma a_recognized_bond_of_origin_can_ground_attachment_to_a_spouse_without_identifying_marriage_with_all_kinship:
  fixes spousal neighbour :: "'bond"
    and recognized attached lasting owesLove married :: "'bond \<Rightarrow> bool"
  assumes "recognized spousal"
    "\<forall> p. recognized p \<longrightarrow> attached p"
    "\<forall> p. attached p \<longrightarrow> lasting p"
    "owesLove spousal \<and> owesLove neighbour"
    "married spousal \<and> \<not> married neighbour"
  shows "(lasting spousal \<and> married spousal) \<and> (owesLove neighbour \<and> \<not> married neighbour) \<and> \<not> (\<forall> p. owesLove p \<longrightarrow> married p)"
  using origin_from_a_spouse_as_a_sign_of_enduring_union[where pair=spousal and sharedOrigin=recognized and attachment=attached and lastingAssociation=lasting, OF assms(1-3)] assms(4,5) by blast

lemma contributing_to_a_common_household_end_can_extend_the_partnership_beyond_a_reproductive_act:
  fixes firstWork secondWork generation :: "'action"
    and household :: "'end"
    and serves :: "'action \<Rightarrow> 'end \<Rightarrow> bool"
  assumes "serves firstWork household \<and> serves secondWork household"
    "firstWork \<noteq> secondWork"
    "secondWork \<noteq> generation"
  shows "(\<exists> x y. x \<noteq> y \<and> serves x household \<and> serves y household) \<and> \<not> (\<forall> x. serves x household \<longrightarrow> x = generation)"
  using assms by blast

lemma the_relation_of_the_church_to_christ_interprets_the_direction_of_the_genesis_figure_without_identifying_its_bearers:
  fixes adam eve :: "'figure"
    and christ church :: "'referent"
    and signifies :: "'figure \<Rightarrow> 'referent"
  assumes "signifies adam = christ"
    "signifies eve = church"
    "christ \<noteq> church"
  shows "(signifies eve = church \<and> signifies adam = christ) \<and> \<not> (signifies eve = christ \<and> signifies adam = church) \<and> eve \<noteq> adam"
  using assms by metis

lemma a_reason_specific_to_the_foundation_of_the_human_household_blocks_the_inference_from_other_sexed_animals:
  fixes task1 task2 generation :: "'action"
    and home :: "'end"
    and serves :: "'action \<Rightarrow> 'end \<Rightarrow> bool"
    and bothSexed :: "bool"
  assumes "bothSexed"
    "serves task1 home \<and> serves task2 home"
    "task1 \<noteq> task2"
    "task2 \<noteq> generation"
  shows "bothSexed \<and> \<not> (\<forall> a. serves a home \<longrightarrow> a = generation)"
  using contributing_to_a_common_household_end_can_extend_the_partnership_beyond_a_reproductive_act[where firstWork=task1 and secondWork=task2 and generation=generation and household=home and serves=serves, OF assms(2-4)] assms(1) by blast

lemma a_rule_limiting_the_matter_of_natural_generation_does_not_limit_all_divine_formation_within_a_species:
  fixes adam eve :: "'person"
    and clay rib seed :: "'matter"
    and material :: "'person \<Rightarrow> 'matter"
    and ordinary human :: "'person \<Rightarrow> bool"
  assumes "human adam \<and> human eve"
    "material adam = clay"
    "material eve = rib"
    "clay \<noteq> rib"
    "\<forall> p. ordinary p \<longrightarrow> material p = seed"
  shows "(\<forall> p q. ordinary p \<longrightarrow> ordinary q \<longrightarrow> material p = material q) \<and> \<not> (\<forall> p q. human p \<longrightarrow> human q \<longrightarrow> material p = material q)"
  using assms by metis

lemma derivation_of_the_first_womans_body_from_the_man_does_not_give_the_filiation_presupposed_by_the_objection:
  fixes adam eve :: "'person"
    and takenFrom naturallyBegotten daughter :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "takenFrom eve adam"
    "\<not> naturallyBegotten eve adam"
    "\<forall> x y. daughter x y \<longrightarrow> naturallyBegotten x y"
  shows "(takenFrom eve adam \<and> \<not> daughter eve adam) \<and> \<not> (\<forall> x y. takenFrom x y \<longrightarrow> daughter x y)"
  using assms by blast

end
