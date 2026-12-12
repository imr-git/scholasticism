theory Aquinas_TheColumnAndTheNewRelation
  imports Aquinas_AnalogicalNamingAndThePriorityOfItsTerms
begin

lemma the_eternity_of_divine_power_and_action_does_not_date_a_title_without_a_transfer_rule:
  fixes lord creator :: "'kind"
    and groundedInEssence eternalTitle :: "'kind \<Rightarrow> bool"
  assumes "groundedInEssence lord \<and> groundedInEssence creator"
    "\<forall> n. groundedInEssence n \<longrightarrow> eternalTitle n"
  shows "eternalTitle lord \<and> eternalTitle creator"
  using assms by auto

lemma the_objection_interprets_every_new_description_as_an_intrinsic_becoming:
  fixes newlyTrue :: "'kind \<Rightarrow> bool"
    and divineChange :: "bool"
  assumes "\<forall> n. newlyTrue n \<longrightarrow> divineChange"
    "\<not> divineChange"
  shows "\<not> (\<exists> n. newlyTrue n)"
  using assms by auto

lemma jeremiahs_eternal_love_yields_eternal_lordship_only_if_all_relative_names_have_the_same_temporal_behavior:
  fixes loves lord :: "'kind"
    and relative eternal :: "'kind \<Rightarrow> bool"
  assumes "relative loves \<and> eternal loves"
    "relative lord"
    "\<forall> x y. relative x \<longrightarrow> relative y \<longrightarrow> eternal x \<longrightarrow> eternal y"
  shows "eternal lord"
  using assms by auto

lemma the_dilemma_about_the_location_of_the_relation_needs_a_rule_against_denomination_from_a_correlative:
  fixes inGod intrinsicToCreatureOnly denomByOpposite eternal :: "bool"
  assumes "inGod \<or> intrinsicToCreatureOnly"
    "intrinsicToCreatureOnly \<longrightarrow> denomByOpposite"
    "\<not> denomByOpposite"
    "inGod \<longrightarrow> eternal"
  shows "eternal"
  using assms by auto

lemma the_whiteness_analogy_assumes_real_lordship_needs_an_intrinsic_relation_of_dominion:
  fixes realLord intrinsicDominion :: "bool"
  assumes "realLord"
    "realLord \<longrightarrow> intrinsicDominion"
  shows "\<not> (realLord \<and> \<not> intrinsicDominion)"
  using assms by auto

lemma the_priority_of_a_knowable_object_yields_eternal_lordship_only_if_the_titles_share_its_asymmetry:
  fixes subjectsPrior knowledgeCanBeAbsent lordCanLackSubject lordBeforeCreation :: "bool"
  assumes "subjectsPrior"
    "knowledgeCanBeAbsent"
    "subjectsPrior \<longrightarrow> knowledgeCanBeAbsent \<longrightarrow> lordCanLackSubject"
    "lordCanLackSubject \<longrightarrow> lordBeforeCreation"
  shows "lordBeforeCreation"
  using assms by auto

lemma augustines_new_relative_lordship_can_be_instantiated_by_one_created_subject_beginning_to_exist:
  fixes earlier later :: "'kind"
    and creature :: "'person"
    and existsAt lordOf :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<not> existsAt creature earlier"
    "existsAt creature later"
    "\<forall> p t. lordOf p t \<longrightarrow> existsAt p t"
    "\<forall> p t. existsAt p t \<longrightarrow> lordOf p t"
  shows "(\<not> lordOf creature earlier \<and> lordOf creature later) \<and> earlier \<noteq> later"
  using a_later_created_subject_suffices_for_a_temporally_new_lordship_even_if_time_itself_did_not_begin_in_time[where earlier=earlier and later=later and human=creature and existsAt=existsAt and lordOf=lordOf, OF assms] .

lemma three_pairings_of_real_and_conceptual_relations_are_distinguished_by_their_two_ends:
  fixes identityCase doubleCase knowledgeCase :: "'kind"
    and realFirst realSecond :: "'kind \<Rightarrow> bool"
  assumes "\<not> realFirst identityCase \<and> \<not> realSecond identityCase"
    "realFirst doubleCase \<and> realSecond doubleCase"
    "realFirst knowledgeCase \<and> \<not> realSecond knowledgeCase"
  shows "identityCase \<noteq> knowledgeCase \<and> knowledgeCase \<noteq> doubleCase \<and> identityCase \<noteq> doubleCase"
  using assms by auto

lemma the_animal_changes_the_columns_right_hand_designation_without_a_change_in_the_column:
  fixes earlier later :: "'kind"
    and subjectExists titleApplies :: "'kind \<Rightarrow> bool"
    and divineState :: "'kind \<Rightarrow> 'kind"
  assumes "\<not> subjectExists earlier"
    "subjectExists later"
    "\<forall> t. titleApplies t \<longleftrightarrow> subjectExists t"
    "divineState earlier = divineState later"
  shows "(\<not> titleApplies earlier \<and> titleApplies later \<and> divineState earlier = divineState later) \<and> earlier \<noteq> later"
  using temporal_predication_from_a_changed_correlative[where earlier=earlier and later=later and creatureRelated=subjectExists and titleApplies=titleApplies and divineState=divineState, OF assms] assms(1,2) by blast

lemma the_two_orders_of_signification_share_a_temporal_correlative_while_presupposing_eternal_action_or_power:
  fixes lord creator :: "'kind"
    and directlyRelational directlyEssential temporalReference eternalGround :: "'kind \<Rightarrow> bool"
  assumes "directlyRelational lord \<and> directlyEssential creator"
    "temporalReference lord \<and> temporalReference creator"
    "eternalGround lord \<and> eternalGround creator"
  shows "(directlyRelational lord \<and> temporalReference lord \<and> eternalGround lord) \<and> (directlyEssential creator \<and> temporalReference creator \<and> eternalGround creator)"
  using assms by auto

lemma the_psalms_new_refuge_title_need_not_change_the_subject_in_which_the_faithful_find_refuge:
  fixes before after :: "'kind"
    and refugeForUs :: "'kind \<Rightarrow> bool"
    and subjectState :: "'kind \<Rightarrow> nat"
  assumes "\<not> refugeForUs before \<and> refugeForUs after"
    "subjectState before = subjectState after"
  shows "before \<noteq> after \<and> subjectState before = subjectState after"
  using assms by auto

lemma eternal_intention_and_the_beginning_of_its_outward_effect_have_different_dates_of_attribution:
  fixes earlier later :: "'kind"
    and loved effectExists :: "'kind \<Rightarrow> bool"
  assumes "loved earlier \<and> loved later"
    "\<not> effectExists earlier \<and> effectExists later"
  shows "(\<exists> t. loved t \<and> \<not> effectExists t) \<and> (\<exists> t. loved t \<and> effectExists t)"
  using assms by auto

lemma a_real_relation_in_the_creature_can_ground_the_converse_description_of_god:
  fixes creature god :: "'person"
    and depends :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and namedRelativeTo :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and acquiredAccident :: "'person \<Rightarrow> bool"
  assumes "depends creature god"
    "\<forall> x y. depends x y \<longrightarrow> namedRelativeTo y x"
    "\<not> acquiredAccident god"
  shows "namedRelativeTo god creature \<and> \<not> acquiredAccident god"
  using assms by auto

lemma a_subjects_real_subjection_makes_the_correlative_lordship_true:
  fixes creature god :: "'person"
    and subjectTo lordOver :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "subjectTo creature god"
    "\<forall> x y. lordOver y x \<longleftrightarrow> subjectTo x y"
  shows "lordOver god creature \<and> subjectTo creature god"
  using assms by auto

lemma a_potentially_knowable_thing_and_an_actually_known_thing_have_different_correlative_conditions:
  fixes before :: "'kind"
    and knowable actuallyKnown actOfKnowledge lord subject :: "'kind \<Rightarrow> bool"
  assumes "knowable before \<and> \<not> actOfKnowledge before"
    "\<forall> t. actuallyKnown t \<longrightarrow> actOfKnowledge t"
    "\<not> subject before"
    "\<forall> t. lord t \<longrightarrow> subject t"
  shows "knowable before \<and> \<not> actuallyKnown before \<and> \<not> lord before"
  using assms by auto

lemma a_temporal_reference_to_the_creature_is_compatible_with_the_direct_signification_of_essence_through_the_divine_act:
  fixes creator foreknower :: "'kind"
    and operation relation :: "'person"
    and relative relationNamesEssence :: "'kind \<Rightarrow> bool"
    and essenceUnder :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and appliesAt :: "'kind \<Rightarrow> nat \<Rightarrow> bool"
    and earlier later :: "nat"
  assumes "relative creator \<and> \<not> relationNamesEssence creator"
    "relative foreknower \<and> relationNamesEssence foreknower"
    "\<forall> t. essenceUnder t relation \<longleftrightarrow> relationNamesEssence t"
    "essenceUnder creator operation"
    "\<not> appliesAt creator earlier \<and> appliesAt creator later"
  shows "(essenceUnder creator operation \<and> \<not> essenceUnder creator relation \<and> operation \<noteq> relation) \<and> (\<not> appliesAt creator earlier \<and> appliesAt creator later) \<and> \<not> (\<forall> n. relative n \<longrightarrow> relationNamesEssence n)"
  using the_operation_and_the_relation_supply_distinct_considerations_of_the_name_creator_in_aquinass_explanation_of_the_master[where creator=creator and foreknower=foreknower and act=operation and relation=relation and relative=relative and relationallyNamesEssence=relationNamesEssence and signifiesEssenceUnder=essenceUnder, OF assms(1,2,3,4)] assms(5) by blast

end
