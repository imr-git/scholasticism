theory The_Order_Of_Fear_Consent_And_Choice_Under_Pressure_Disputed
  imports Charity_The_Limits_Of_Human_Judgment_And_Witness_By_Deeds_Disputed
begin

lemma aristotles_exemption_of_passions_from_blame_excludes_fault_only_if_it_covers_every_manner_of_fearing:
  fixes passion blameworthy fault :: "'a \<Rightarrow> bool"
    and fear :: "'a"
  assumes "passion fear"
    "\<forall> a. passion a \<longrightarrow> \<not> blameworthy a"
    "\<forall> a. fault a \<longrightarrow> blameworthy a"
  shows "\<not> fault fear"
  using assms by blast

lemma a_scriptural_command_to_fear_in_one_description_establishes_at_most_one_case_outside_fault:
  fixes feared commanded fault :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "feared response \<and> commanded response"
    "\<forall> a. commanded a \<longrightarrow> \<not> fault a"
  shows "\<exists> a. feared a \<and> \<not> fault a"
  using assms by blast

lemma aristotles_earthquake_example_establishes_a_natural_fear_under_the_objections_account_of_nature:
  fixes naturalFear sinful :: "'a \<Rightarrow> bool"
    and response :: "'a"
  assumes "naturalFear response"
    "\<forall> a. naturalFear a \<longrightarrow> \<not> sinful a"
  shows "\<not> (\<forall> a. naturalFear a \<longrightarrow> sinful a)"
  using assms by blast

lemma the_admonitions_in_matthew_and_ezekiel_supply_a_case_where_fear_can_be_wrongly_ordered:
  fixes recoilsFromDuty disordered :: "'a \<Rightarrow> bool"
    and warnedAgainst :: "'a"
  assumes "recoilsFromDuty warnedAgainst"
    "\<forall> a. recoilsFromDuty a \<longrightarrow> disordered a"
  shows "\<exists> a. recoilsFromDuty a \<and> disordered a"
  using assms by blast

lemma recoil_is_common_to_ordered_and_disordered_fear_and_therefore_cannot_by_itself_determine_blame:
  fixes recoils blameworthy :: "'a \<Rightarrow> bool"
    and ordered disordered :: "'a"
  assumes "recoils ordered \<and> \<not> blameworthy ordered"
    "recoils disordered \<and> blameworthy disordered"
  shows "\<not> (\<forall> a. recoils a \<longrightarrow> blameworthy a) \<and> \<not> (\<forall> a. recoils a \<longrightarrow> \<not> blameworthy a)"
  using assms by blast

lemma a_fear_of_failing_in_a_duty_can_be_rationally_ordered_in_aquinass_reading_of_ephesians:
  fixes ordered fear disordered :: "'a \<Rightarrow> bool"
    and care :: "'a"
  assumes "fear care"
    "ordered care"
    "\<forall> a. ordered a \<longrightarrow> \<not> disordered a"
  shows "\<exists> a. fear a \<and> \<not> disordered a"
  by (rule fear_fitting_a_reasoned_order_of_avoidance_need_not_be_disordered[where fittingFear=ordered and prudentialCaution=care]) (use assms in auto)+

lemma the_absence_of_a_good_to_be_secured_by_endurance_can_make_avoidance_of_a_natural_danger_fitting:
  fixes canResist bearingServesGood fittingToAvoid :: "'d \<Rightarrow> bool"
    and danger :: "'d"
  assumes "\<not> canResist danger \<and> \<not> bearingServesGood danger"
    "\<forall> d. \<not> canResist d \<longrightarrow> \<not> bearingServesGood d \<longrightarrow> fittingToAvoid d"
  shows "fittingToAvoid danger"
  using assms by blast

lemma the_glosses_on_fear_include_loss_of_goods_and_honor_outside_mortal_danger:
  fixes fear mortalDanger cowardiceProper :: "'a \<Rightarrow> bool"
    and loss :: "'a"
  assumes "fear loss"
    "\<not> mortalDanger loss"
    "\<forall> a. cowardiceProper a \<longrightarrow> mortalDanger a"
  shows "\<exists> a. fear a \<and> \<not> cowardiceProper a"
  by (rule fear_has_a_broader_extension_than_cowardice_properly_opposed_to_fortitude[where otherFear=loss and concernsMortalDanger=mortalDanger]) (use assms in auto)+

lemma the_case_of_cato_questions_whether_an_exterior_resemblance_suffices_for_courage:
  fixes resemblesCourage arisesFromCourage :: "'a \<Rightarrow> bool"
    and deed :: "'a"
  assumes "resemblesCourage deed"
    "\<forall> a. resemblesCourage a \<longrightarrow> arisesFromCourage a"
  shows "arisesFromCourage deed"
  using assms by blast

lemma a_connection_between_fear_and_despair_does_not_assign_every_fear_to_the_same_virtue_as_theological_hope:
  fixes causes :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and opposes :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
    and fear despair :: "'p"
    and hope :: "'v"
  assumes "causes fear despair"
    "opposes despair hope"
    "\<forall> p q v. causes p q \<longrightarrow> opposes q v \<longrightarrow> opposes p v"
  shows "opposes fear hope"
  using assms by blast

lemma aristotles_contrast_of_timidity_with_fortitude_selects_the_principal_case_of_disordered_fear:
  fixes disorderedFear concernsMortalDanger opposesFortitude :: "'a \<Rightarrow> bool"
    and timidAct :: "'a"
  assumes "disorderedFear timidAct"
    "concernsMortalDanger timidAct"
    "\<forall> a. disorderedFear a \<longrightarrow> concernsMortalDanger a \<longrightarrow> opposesFortitude a"
  shows "opposesFortitude timidAct"
  using assms by blast

lemma the_general_sense_of_disordered_fear_can_involve_distinct_virtues_according_to_the_good_feared_lost:
  fixes object :: "'f \<Rightarrow> 'g"
    and monetaryFear mortalFear :: "'f"
  assumes "object monetaryFear \<noteq> object mortalFear"
  shows "monetaryFear \<noteq> mortalFear"
  using assms by auto

lemma an_outwardly_steadfast_appearance_does_not_establish_the_selection_of_the_due_good:
  fixes appearsCourageous choosesDueEnd fromVirtue :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "appearsCourageous act"
    "\<not> choosesDueEnd act"
    "\<forall> a. fromVirtue a \<longrightarrow> choosesDueEnd a"
  shows "\<exists> a. appearsCourageous a \<and> \<not> fromVirtue a"
  by (rule the_outward_appearance_of_courage_alone_does_not_establish_the_choice_required_by_a_moral_virtue[where choosesDueEnd=choosesDueEnd and act=act]) (use assms in auto)+

lemma a_genus_specific_causal_claim_about_despair_cannot_identify_divine_goods_with_bodily_goods:
  fixes domain :: "'p \<Rightarrow> 'g"
    and causesInSameGenus :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and bodilyFear theologicalDespair :: "'p"
  assumes "domain bodilyFear \<noteq> domain theologicalDespair"
    "\<forall> p q. causesInSameGenus p q \<longrightarrow> domain p = domain q"
  shows "\<not> causesInSameGenus bodilyFear theologicalDespair"
  using assms by blast

lemma the_objection_concerning_sensuality_limits_its_inference_to_a_movement_that_has_not_reached_consent:
  fixes movement consent completedFault :: "'a \<Rightarrow> bool"
    and fear :: "'a"
  assumes "movement fear"
    "\<not> consent fear"
    "\<forall> a. completedFault a \<longrightarrow> consent a"
  shows "movement fear \<and> \<not> completedFault fear"
  by (rule a_first_motion_without_consent_to_act_or_to_delight_falls_outside_the_direct_prohibition_of_consent[where consentToActOrDelight=consent]) (use assms in auto)+

lemma the_use_of_the_gloss_on_judges_requires_treating_recoverability_as_incompatible_with_grave_fault:
  fixes canBeRecalled graveChoice :: "'a \<Rightarrow> bool"
    and fearful :: "'a"
  assumes "canBeRecalled fearful"
    "\<forall> a. graveChoice a \<longrightarrow> \<not> canBeRecalled a"
  shows "\<not> graveChoice fearful"
  using assms by blast

lemma falling_short_of_a_counsel_in_the_gloss_on_deuteronomy_does_not_establish_a_violation_of_a_precept:
  fixes missesCounsel violatesPrecept graveByViolation :: "'a \<Rightarrow> bool"
    and failure :: "'a"
  assumes "missesCounsel failure"
    "\<not> violatesPrecept failure"
    "\<forall> a. graveByViolation a \<longrightarrow> violatesPrecept a"
  shows "missesCounsel failure \<and> \<not> graveByViolation failure"
  using assms by blast

lemma the_warning_in_revelation_requires_identifying_the_timidity_to_which_the_penalty_is_attached:
  fixes subjectToNamedPenalty mortalFault :: "'a \<Rightarrow> bool"
    and describedTimidity :: "'a"
  assumes "subjectToNamedPenalty describedTimidity"
    "\<forall> a. subjectToNamedPenalty a \<longrightarrow> mortalFault a"
  shows "mortalFault describedTimidity"
  using assms by blast

lemma the_reply_limits_the_first_objection_to_sensitive_fear_remaining_without_deliberate_consent:
  fixes sensoryFear deliberateConsent graveThroughConsent :: "'a \<Rightarrow> bool"
    and movement :: "'a"
  assumes "sensoryFear movement"
    "\<not> deliberateConsent movement"
    "\<forall> a. graveThroughConsent a \<longrightarrow> deliberateConsent a"
  shows "\<exists> a. sensoryFear a \<and> \<not> graveThroughConsent a"
  by (rule unconsented_fear_is_distinguished_from_a_grave_deliberate_choice[where deliberateConsent=deliberateConsent and movement=movement]) (use assms in auto)+

lemma a_serious_choice_can_be_revoked_before_it_is_carried_into_effect:
  fixes graveAtChoice canBeRecalled :: "'a \<Rightarrow> bool"
    and resolution :: "'a"
  assumes "graveAtChoice resolution"
    "canBeRecalled resolution"
  shows "\<not> (\<forall> a. graveAtChoice a \<longrightarrow> \<not> canBeRecalled a)"
  using assms by blast

lemma an_occasion_short_of_a_counsel_can_have_a_reasonable_explanation_without_a_breach_of_a_binding_command:
  fixes missesCounsel reasonableGround disordered :: "'a \<Rightarrow> bool"
    and caseOfFear :: "'a"
  assumes "missesCounsel caseOfFear"
    "reasonableGround caseOfFear"
    "\<forall> a. reasonableGround a \<longrightarrow> \<not> disordered a"
  shows "\<exists> a. missesCounsel a \<and> \<not> disordered a"
  using assms by blast

lemma the_objection_to_mitigation_assumes_that_fear_is_considered_under_the_respect_in_which_it_is_wrong:
  fixes culpableFear excusesAsSuch :: "'a \<Rightarrow> bool"
    and fear :: "'a"
  assumes "culpableFear fear"
    "\<forall> a. culpableFear a \<longrightarrow> \<not> excusesAsSuch a"
  shows "\<not> excusesAsSuch fear"
  using assms by blast

lemma an_inevitable_event_need_not_be_indifferent_with_respect_to_its_time:
  fixes early later :: "nat"
  assumes "early < later"
  shows "early \<noteq> later"
  using assms by arith

lemma the_dilemma_about_spiritual_and_temporal_harms_depends_on_excluding_excuse_in_both_branches:
  fixes spiritual temporal excuses :: "'f \<Rightarrow> bool"
    and fear :: "'f"
  assumes "spiritual fear \<or> temporal fear"
    "\<forall> f. spiritual f \<longrightarrow> \<not> excuses f"
    "\<forall> f. temporal f \<longrightarrow> \<not> excuses f"
  shows "\<not> excuses fear"
  using assms by blast

lemma the_historical_canon_on_coerced_ordination_recognizes_an_excusing_circumstance:
  fixes imposedAgainstWill hasGroundOfExcuse :: "'a \<Rightarrow> bool"
    and ordination :: "'a"
  assumes "imposedAgainstWill ordination"
    "\<forall> a. imposedAgainstWill a \<longrightarrow> hasGroundOfExcuse a"
  shows "\<not> (\<forall> a. \<not> hasGroundOfExcuse a)"
  using assms by blast

lemma an_action_chosen_under_pressure_can_still_be_refused_in_the_absence_of_that_pressure:
  fixes chooses refuses :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
    and pressure calm :: "'s"
    and acceptingLoss :: "'a"
  assumes "chooses pressure acceptingLoss"
    "refuses calm acceptingLoss"
    "\<forall> s a. refuses s a \<longrightarrow> \<not> chooses s a"
  shows "chooses pressure acceptingLoss \<and> \<not> chooses calm acceptingLoss \<and> pressure \<noteq> calm"
  by (rule fear_changes_the_circumstances_of_choice[where refuses=refuses]) (use assms in auto)+

lemma loss_of_a_remainder_of_life_is_compatible_with_the_fact_that_both_lives_end:
  fixes shorter longer :: "nat"
  assumes "shorter < longer"
  shows "0 < longer - shorter \<and> shorter + (longer - shorter) = longer"
  using assms by arith

lemma augustines_ranking_of_temporal_goods_allows_a_lesser_loss_to_be_feared_within_measure:
  fixes worseThan reasonableToPreferLossOf :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and greater lesser :: "'g"
  assumes "worseThan greater lesser"
    "\<forall> a b. worseThan a b \<longrightarrow> reasonableToPreferLossOf b a"
  shows "reasonableToPreferLossOf lesser greater"
  by (rule accepting_a_lesser_loss_to_avoid_a_graver_evil_can_be_rational[where worseThan=worseThan]) (use assms in auto)+

end
