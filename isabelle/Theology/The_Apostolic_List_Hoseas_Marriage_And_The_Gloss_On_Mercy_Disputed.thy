theory The_Apostolic_List_Hoseas_Marriage_And_The_Gloss_On_Mercy_Disputed
  imports Canons_Pauline_Lists_And_The_Formal_Ground_Of_Moral_Division_Disputed
begin

lemma joint_enumeration_in_acts_fifteen_does_not_imply_identity_of_every_ground_of_prohibition:
  fixes listed :: "'a \<Rightarrow> bool"
    and ground :: "'a \<Rightarrow> 'k"
    and food conduct :: "'a"
  assumes "listed food \<and> listed conduct"
    "ground food \<noteq> ground conduct"
  shows "\<not> (\<forall> x y. listed x \<longrightarrow> listed y \<longrightarrow> ground x = ground y)"
  using assms by blast

lemma hoseas_divine_command_challenges_a_general_classification_only_if_the_narrated_act_remains_within_the_same_class:
  fixes commanded strictlyDisordered :: "'a \<Rightarrow> bool"
    and hosea :: "'a"
  assumes "commanded hosea"
    "\<forall> a. commanded a \<longrightarrow> \<not> strictlyDisordered a"
  shows "commanded hosea \<and> \<not> strictlyDisordered hosea"
  using assms by blast

lemma the_absence_of_an_explicit_rebuke_for_a_deed_in_genesis_is_not_a_universal_rule_of_approval:
  fixes narratedWithoutComment morallyApproved :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "narratedWithoutComment caseAtIssue"
    "\<not> morallyApproved caseAtIssue"
  shows "\<not> (\<forall> a. narratedWithoutComment a \<longrightarrow> morallyApproved a)"
  by (rule the_narrative_of_sauls_request_would_authorize_it_only_if_the_response_established_approval[where receivesResponse=narratedWithoutComment and approvedMeans=morallyApproved and request=caseAtIssue, OF assms])

lemma the_argument_from_no_injury_requires_excluding_every_good_of_a_neighbor_that_might_be_involved:
  fixes directOffenseAgainstGod harmsNeighborsGood againstNeighborLove :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "\<not> directOffenseAgainstGod act"
    "harmsNeighborsGood act"
    "\<forall> a. harmsNeighborsGood a \<longrightarrow> againstNeighborLove a"
  shows "\<not> directOffenseAgainstGod act \<and> againstNeighborLove act"
  using assms by blast

lemma the_objection_from_the_gloss_on_mercy_requires_the_promise_to_hold_without_repentance:
  fixes mercy repents :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "mercy person"
    "\<not> repents person"
  shows "\<not> (\<forall> p. mercy p \<longrightarrow> (mercy p \<and> repents p))"
  using assms by blast

lemma augustines_analogy_between_nutrition_and_generation_does_not_make_the_consequences_of_each_individual_act_equal:
  fixes servesPreservation :: "'a \<Rightarrow> bool"
    and materialImpact :: "'a \<Rightarrow> nat"
    and meal unionAct :: "'a"
  assumes "servesPreservation meal \<and> servesPreservation unionAct"
    "materialImpact meal \<noteq> materialImpact unionAct"
  shows "\<not> (\<forall> x y. servesPreservation x \<longrightarrow> servesPreservation y \<longrightarrow> materialImpact x = materialImpact y)"
  using assms by blast

lemma aquinass_inference_from_tobit_depends_on_reading_crimen_as_signifying_a_mortal_sin:
  fixes calledCrimen mortalByKind :: "'a \<Rightarrow> bool"
    and conduct :: "'a"
  assumes "calledCrimen conduct"
    "\<forall> a. calledCrimen a \<longrightarrow> mortalByKind a"
  shows "mortalByKind conduct"
  using assms by blast

lemma the_galatian_warning_about_exclusion_from_the_kingdom_yields_a_conclusion_through_a_distinct_theological_premise:
  fixes listed excludes mortal :: "'a \<Rightarrow> bool"
    and conduct :: "'a"
  assumes "listed conduct"
    "\<forall> a. listed a \<longrightarrow> excludes a"
    "\<forall> a. excludes a \<longrightarrow> mortal a"
  shows "mortal conduct"
  using assms by blast

lemma the_argument_from_equal_penances_needs_a_rule_linking_this_canonical_grouping_to_gravity:
  fixes penance :: "'a \<Rightarrow> 'k"
    and grave :: "'a \<Rightarrow> bool"
    and conduct perjury :: "'a"
  assumes "penance conduct = penance perjury"
    "grave perjury"
    "\<forall> a b. penance a = penance b \<longrightarrow> grave b \<longrightarrow> grave a"
  shows "grave conduct"
  using assms by blast

lemma risk_of_discord_supplies_a_common_ground_for_restrictions_with_different_underlying_moral_descriptions:
  fixes canCauseDiscord restricted independentlyWrong :: "'a \<Rightarrow> bool"
    and food conduct :: "'a"
  assumes "canCauseDiscord food \<and> \<not> independentlyWrong food"
    "canCauseDiscord conduct \<and> independentlyWrong conduct"
    "\<forall> a. canCauseDiscord a \<longrightarrow> restricted a"
  shows "(restricted food \<and> restricted conduct) \<and> \<not> (\<forall> a. restricted a \<longrightarrow> independentlyWrong a)"
  using assms by blast

lemma aquinass_reading_of_hosea_distinguishes_the_narrative_description_from_the_evaluation_under_its_special_command:
  fixes namedByOrdinaryPattern divinelyCommanded strictFault :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "namedByOrdinaryPattern episode"
    "divinelyCommanded episode"
    "\<forall> a. divinelyCommanded a \<longrightarrow> \<not> strictFault a"
  shows "namedByOrdinaryPattern episode \<and> \<not> strictFault episode"
  using assms by blast

lemma aquinass_different_readings_of_abraham_jacob_and_judah_disallow_a_uniform_inference_from_the_narrative_reports:
  fixes reported excused :: "'a \<Rightarrow> bool"
    and judah :: "'a"
  assumes "reported judah"
    "\<not> excused judah"
  shows "\<not> (\<forall> a. reported a \<longrightarrow> excused a)"
  by (rule the_narrative_of_sauls_request_would_authorize_it_only_if_the_response_established_approval[where receivesResponse=reported and approvedMeans=excused and request=judah, OF assms])

lemma the_conclusion_about_neighbor_love_depends_on_the_claim_that_the_act_harms_the_prospective_childs_good:
  fixes outsideMarriage imperilsProvision againstNeighborLove :: "'a \<Rightarrow> bool"
    and conduct :: "'a"
  assumes "outsideMarriage conduct"
    "\<forall> a. outsideMarriage a \<longrightarrow> imperilsProvision a"
    "\<forall> a. imperilsProvision a \<longrightarrow> againstNeighborLove a"
  shows "againstNeighborLove conduct"
  using assms by blast

lemma mercy_can_dispose_a_person_toward_grace_and_repentance_without_guaranteeing_forgiveness_in_final_impenitence:
  fixes mercy disposed repents forgiven :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "mercy person"
    "\<forall> p. mercy p \<longrightarrow> disposed p"
    "\<not> repents person"
    "\<forall> p. forgiven p \<longrightarrow> repents p"
  shows "disposed person \<and> \<not> forgiven person"
  using assms by blast

lemma the_comparison_of_a_single_meal_with_an_act_ordered_to_generation_needs_the_same_degree_of_harm_to_the_good_in_question:
  fixes risksLifeGood graveByKind :: "'a \<Rightarrow> bool"
    and meal unionAct :: "'a"
  assumes "\<not> risksLifeGood meal"
    "risksLifeGood unionAct"
    "\<forall> a. risksLifeGood a \<longrightarrow> graveByKind a"
  shows "graveByKind unionAct \<and> \<not> (\<forall> a b. risksLifeGood a \<longleftrightarrow> risksLifeGood b)"
  using assms by blast

end
