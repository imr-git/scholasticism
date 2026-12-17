theory The_Orders_Of_Reception_Perfection_And_Necessity
  imports Lombard_Institution_And_Prefiguration_Arguments The_Number_Of_Rites_And_The_Differences_Among_Their_Ends
begin

lemma the_priority_of_generation_to_regeneration_would_put_marriage_first_if_the_order_of_origins_were_the_order_of_sacramental_offices:
  fixes marriage baptism :: "'r"
    and priorInNature priorInList :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "priorInNature marriage baptism"
    "\<forall> x y. priorInNature x y \<longrightarrow> priorInList x y"
  shows "priorInList marriage baptism"
  using assms by blast

lemma priority_as_an_office_of_nature_can_coexist_with_a_later_rank_under_the_sacramental_order:
  fixes marriage baptism :: "'r"
    and naturalBefore officeBefore :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "naturalBefore marriage baptism"
    "officeBefore baptism marriage"
    "\<forall> x y. officeBefore x y \<longrightarrow> \<not> officeBefore y x"
  shows "naturalBefore marriage baptism \<and> \<not> officeBefore marriage baptism"
  using assms by blast

lemma the_agent_is_prior_to_an_action_in_the_order_of_its_execution:
  fixes orders rite :: "'r"
    and suppliesAgent precedesInExercise :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "suppliesAgent orders rite"
    "\<forall> a b. suppliesAgent a b \<longrightarrow> precedesInExercise a b"
  shows "precedesInExercise orders rite"
  using assms by blast

lemma personal_initiation_can_precede_appointment_to_perfect_others_even_where_that_office_precedes_its_exercise:
  fixes initiation ordination ministry :: "'e"
    and precedes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "precedes initiation ordination"
    "precedes ordination ministry"
    "\<forall> x y z. precedes x y \<longrightarrow> precedes y z \<longrightarrow> precedes x z"
  shows "precedes initiation ministry \<and> precedes ordination ministry"
  using assms by blast

lemma nourishment_can_precede_growth_as_a_cause_of_its_production:
  fixes nourishment growth :: "'e"
    and helpsProduce priorAsCause :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "helpsProduce nourishment growth"
    "\<forall> a b. helpsProduce a b \<longrightarrow> priorAsCause a b"
  shows "priorAsCause nourishment growth"
  using assms by blast

lemma the_masters_order_of_confirmation_and_eucharist_can_stand_with_dionysius_under_two_uses_of_nourishment:
  fixes baptism confirmation eucharist penance anointing orders marriage :: "'r"
    and rites :: "'r list"
    and priorInAcquisition priorInMaintenance :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "rites = [baptism, confirmation, eucharist, penance, anointing, orders, marriage]"
    "confirmation \<noteq> eucharist"
    "priorInAcquisition eucharist confirmation"
    "priorInMaintenance confirmation eucharist"
    "\<forall> a b. priorInMaintenance a b \<longrightarrow> \<not> priorInMaintenance b a"
  shows "(take 2 (drop 1 rites) = [confirmation, eucharist] \<and> take 2 (drop 1 rites) \<noteq> [eucharist, confirmation]) \<and> (priorInAcquisition eucharist confirmation \<and> \<not> priorInMaintenance eucharist confirmation)"
proof -
  note sequence = the_masters_list_places_confirmation_second_and_eucharist_third_among_the_seven_rites[where baptism=baptism and confirmation=confirmation and eucharist=eucharist and penance=penance and anointing=anointing and orders=orders and marriage=marriage and rites=rites, OF assms(1,2)]
  from sequence assms(3-5) show ?thesis by blast
qed

lemma penance_precedes_eucharistic_reception_in_the_case_for_which_it_is_a_required_preparation:
  fixes recipient :: "'p"
    and needsPreparation receivesPenanceFirst :: "'p \<Rightarrow> bool"
  assumes "needsPreparation recipient"
    "\<forall> p. needsPreparation p \<longrightarrow> receivesPenanceFirst p"
  shows "receivesPenanceFirst recipient"
  using assms by blast

lemma a_recipient_without_mortal_sin_prevents_making_penance_a_universal_prerequisite_to_the_eucharist:
  fixes recipient :: "'p"
    and eligible needsPenance mortalFault :: "'p \<Rightarrow> bool"
  assumes "eligible recipient \<and> \<not> mortalFault recipient"
    "\<forall> p. needsPenance p \<longrightarrow> mortalFault p"
  shows "\<not> (\<forall> p. eligible p \<longrightarrow> needsPenance p)"
  using assms by blast

lemma proximity_to_the_last_end_could_make_anointing_last_only_within_the_order_for_which_that_proximity_ranks_rites:
  fixes anointing :: "'r"
    and closest :: "'r \<Rightarrow> bool"
    and afterInList :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "closest anointing"
    "\<forall> r s. closest r \<longrightarrow> \<not> afterInList s r"
  shows "\<forall> s. \<not> afterInList s anointing"
  using assms by blast

lemma being_last_among_personal_rites_is_compatible_with_a_later_communal_rite:
  fixes anointing orders :: "'r"
    and personal :: "'r \<Rightarrow> bool"
    and afterInList :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "\<forall> r. personal r \<longrightarrow> \<not> afterInList r anointing"
    "afterInList orders anointing"
  shows "\<not> personal orders \<and> \<not> (\<forall> r. \<not> afterInList r anointing)"
  using assms by blast

lemma the_customary_sequence_preserves_the_priority_of_generation_to_the_end_through_the_intermediate_perfection:
  fixes baptism confirmation eucharist :: "'r"
    and beforeByNature :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "beforeByNature baptism confirmation"
    "beforeByNature confirmation eucharist"
    "\<forall> x y z. beforeByNature x y \<longrightarrow> beforeByNature y z \<longrightarrow> beforeByNature x z"
  shows "beforeByNature baptism eucharist"
  by (rule generation_precedes_growth_and_growth_precedes_the_perfection_of_an_end[where baptism=baptism and confirmation=confirmation and eucharist=eucharist and beforeByNature=beforeByNature, OF assms(1-3)])

lemma ranking_a_common_good_above_a_private_one_yields_the_objection_only_if_the_eucharistic_good_is_exclusively_private:
  fixes marriage eucharist :: "'r"
    and servesCommon purelyPrivate :: "'r \<Rightarrow> bool"
    and outranks :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "servesCommon marriage"
    "purelyPrivate eucharist"
    "\<forall> x y. servesCommon x \<longrightarrow> purelyPrivate y \<longrightarrow> outranks x y"
  shows "outranks marriage eucharist"
  using assms by blast

lemma the_common_spiritual_good_contained_in_the_eucharist_excludes_classification_as_purely_private:
  fixes marriage eucharist :: "'r"
    and commonBodily commonSpiritual solelyPrivate :: "'r \<Rightarrow> bool"
  assumes "commonBodily marriage"
    "commonSpiritual eucharist"
    "\<forall> r. commonSpiritual r \<longrightarrow> \<not> solelyPrivate r"
  shows "commonBodily marriage \<and> \<not> solelyPrivate eucharist"
  using assms by blast

lemma ranking_an_office_by_the_rank_of_its_minister_requires_the_ministerial_rank_to_determine_the_rites_overall_dignity:
  fixes confirmation eucharist :: "'r"
    and ministerRank dignity :: "'r \<Rightarrow> nat"
  assumes "ministerRank eucharist < ministerRank confirmation"
    "\<forall> a b. ministerRank a < ministerRank b \<longrightarrow> dignity a < dignity b"
  shows "dignity eucharist < dignity confirmation"
  using assms by blast

lemma authority_to_appoint_to_an_office_can_explain_episcopal_ministry_without_making_appointment_the_end_of_all_offices:
  fixes orders eucharist :: "'r"
    and appoints isEndOfOffices :: "'r \<Rightarrow> bool"
  assumes "appoints orders"
    "isEndOfOffices eucharist \<and> \<not> appoints eucharist"
  shows "(appoints orders \<and> isEndOfOffices eucharist) \<and> orders \<noteq> eucharist"
  using assms by metis

lemma the_surplus_effect_of_character_would_determine_the_higher_rite_only_if_effects_were_ranked_by_that_feature:
  fixes baptism eucharist :: "'r"
    and imprints :: "'r \<Rightarrow> bool"
    and outranks :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "imprints baptism"
    "\<not> imprints eucharist"
    "\<forall> x y. imprints x \<longrightarrow> \<not> imprints y \<longrightarrow> outranks x y"
  shows "outranks baptism eucharist"
  using assms by blast

lemma receiving_the_source_whose_priesthood_is_participated_differs_from_receiving_only_a_created_effect:
  fixes increase christ :: "'e"
    and received graceEffect sourceOfGrace :: "'e \<Rightarrow> bool"
  assumes "received increase"
    "graceEffect increase"
    "received christ"
    "sourceOfGrace christ"
    "\<forall> x. sourceOfGrace x \<longrightarrow> \<not> graceEffect x"
  shows "increase \<noteq> christ \<and> (\<exists> x. received x \<and> graceEffect x) \<and> \<not> (\<forall> x. received x \<longrightarrow> graceEffect x)"
  by (rule receiving_the_source_of_grace_as_well_as_its_increase_exceeds_an_effect_only_account[where increase=increase and christ=christ and received=received and aGraceEffect=graceEffect and sourceOfGrace=sourceOfGrace, OF assms(1-5)])

lemma baptism_is_prior_as_a_condition_of_eucharistic_reception:
  fixes initiated :: "'p"
    and baptized receivesEucharist :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. receivesEucharist p \<longrightarrow> baptized p"
    "baptized initiated \<and> \<not> receivesEucharist initiated"
  shows "(\<forall> p. receivesEucharist p \<longrightarrow> baptized p) \<and> \<not> (\<forall> p. baptized p \<longrightarrow> receivesEucharist p)"
  using assms by blast

lemma the_prior_rite_in_necessity_of_reception_can_remain_ordered_to_the_later_rite_as_end:
  fixes baptism eucharist :: "'r"
    and orderedTo before :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "orderedTo baptism eucharist"
    "before baptism eucharist"
    "\<forall> x y. before x y \<longrightarrow> \<not> before y x"
  shows "orderedTo baptism eucharist \<and> \<not> before eucharist baptism"
  by (rule the_highest_sacrament_as_end_need_not_be_the_first_in_reception[where baptism=baptism and eucharist=eucharist and orderedTo=orderedTo and receivedBefore=before, OF assms(1-3)])

lemma the_dionysian_description_of_eucharistic_completion_relates_a_hierarchical_perfection_to_its_end:
  fixes person :: "'p"
    and completed orderedToEucharist :: "'p \<Rightarrow> bool"
  assumes "completed person"
    "\<forall> p. completed p \<longrightarrow> orderedToEucharist p"
  shows "\<exists> p. completed p \<and> orderedToEucharist p"
  using assms by blast

lemma denial_of_superfluity_implies_strict_necessity_only_if_no_fitting_aid_lies_between_them:
  fixes strictNeed superfluous :: "'r \<Rightarrow> bool"
  assumes "\<forall> r. \<not> superfluous r"
    "\<forall> r. strictNeed r \<or> superfluous r"
  shows "\<forall> r. strictNeed r"
  using assms by blast

lemma a_means_that_improves_the_journey_can_have_a_purpose_although_the_destination_is_attainable_without_it:
  fixes aid :: "'m"
    and improves indispensable superfluous :: "'m \<Rightarrow> bool"
  assumes "improves aid \<and> \<not> indispensable aid"
    "\<forall> m. improves m \<longrightarrow> \<not> superfluous m"
  shows "(\<not> indispensable aid \<and> \<not> superfluous aid) \<and> \<not> (\<forall> m. indispensable m \<or> superfluous m)"
  using assms by blast

lemma reading_john_six_as_requiring_outward_reception_in_every_case_would_make_that_act_necessary_to_life:
  fixes lives eats receivesOutwardly :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. lives p \<longrightarrow> eats p"
    "\<forall> p. eats p \<longrightarrow> receivesOutwardly p"
  shows "\<forall> p. lives p \<longrightarrow> receivesOutwardly p"
  using assms by blast

lemma the_spiritual_reading_of_john_six_allows_the_condition_on_life_to_hold_without_every_person_having_received_outwardly:
  fixes child :: "'p"
    and lives eatsSpiritually receivesOutwardly :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. lives p \<longrightarrow> eatsSpiritually p"
    "lives child \<and> \<not> receivesOutwardly child"
  shows "eatsSpiritually child \<and> \<not> (\<forall> p. lives p \<longrightarrow> receivesOutwardly p)"
  using assms by blast

lemma the_common_incompatibility_of_contempt_with_salvation_sets_a_condition_on_contempt_rather_than_on_every_omission:
  fixes omits despises :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and saved :: "'p \<Rightarrow> bool"
  assumes "\<forall> p r. despises p r \<longrightarrow> \<not> saved p"
    "\<forall> p r. omits p r \<longrightarrow> despises p r"
  shows "\<forall> p r. omits p r \<longrightarrow> \<not> saved p"
  using assms by blast

lemma omitting_orders_or_marriage_when_not_called_to_it_fails_to_satisfy_the_definition_of_contempt:
  fixes person :: "'p"
    and orders :: "'r"
    and omits despises :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and saved :: "'p \<Rightarrow> bool"
  assumes "omits person orders \<and> \<not> despises person orders"
    "\<forall> p r. despises p r \<longrightarrow> \<not> saved p"
  shows "(\<forall> p r. despises p r \<longrightarrow> \<not> saved p) \<and> \<not> (\<forall> p r. omits p r \<longrightarrow> despises p r)"
  using assms by blast

lemma a_baptized_child_who_attains_salvation_without_the_other_rites_refutes_their_universal_individual_necessity:
  fixes child :: "'p"
    and saved baptized ordained :: "'p \<Rightarrow> bool"
  assumes "saved child \<and> baptized child \<and> \<not> ordained child"
  shows "(saved child \<and> baptized child) \<and> \<not> (\<forall> p. saved p \<longrightarrow> ordained p)"
  using assms by blast

end
