theory Aquinas_SupplementPresenceAndRest
  imports Aquinas_SupplementPlaceAndRecompense
begin

lemma the_inference_from_a_mothers_absence_needs_the_premise_that_she_would_exercise_every_available_opportunity:
  fixes mother :: "'e"
    and ordinaryIntervention appearsEachNight :: "'e \<Rightarrow> bool"
  assumes "(\<forall> s. ordinaryIntervention s \<longrightarrow> appearsEachNight s)"
      "\<not> appearsEachNight mother"
  shows "\<not> ordinaryIntervention mother"
  using assms by blast

lemma a_permanent_assignment_excludes_an_exit_that_would_terminate_the_assignment:
  fixes soul :: "'e"
    and assignedThroughout exitsDefinitively :: "'e \<Rightarrow> bool"
  assumes "assignedThroughout soul"
      "(\<forall> s. exitsDefinitively s \<longrightarrow> \<not> assignedThroughout s)"
  shows "\<not> exitsDefinitively soul"
  using assms by blast

lemma an_unchanged_recompense_excludes_temporal_absence_only_if_every_absence_diminishes_what_is_assigned:
  fixes bishop :: "'e"
    and temporarilyAway losesDignity :: "'e \<Rightarrow> bool"
  assumes "temporarilyAway bishop \<and> \<not> losesDignity bishop"
  shows "\<not> ((\<forall> x. temporarilyAway x \<longrightarrow> losesDignity x))"
  using assms by blast

lemma the_argument_against_vigilantius_rules_out_a_universal_incapacity_if_even_one_martyr_can_appear:
  fixes martyr tomb :: "'e"
    and canAttend :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and isMartyr :: "'e \<Rightarrow> bool"
  assumes "isMartyr martyr \<and> canAttend martyr tomb"
  shows "\<not> ((\<forall> m t. isMartyr m \<longrightarrow> \<not> canAttend m t))"
  using assms by blast

lemma universal_immobility_of_a_condemned_spirit_is_contradicted_by_the_demonic_case_assumed_in_the_comparison:
  fixes demon :: "'e"
    and condemned mobile :: "'e \<Rightarrow> bool"
  assumes "condemned demon \<and> mobile demon"
  shows "\<not> ((\<forall> s. condemned s \<longrightarrow> \<not> mobile s))"
  using assms by blast

lemma a_reported_apparition_excludes_the_absence_of_all_appearances_but_does_not_resolve_its_mechanism:
  fixes dead living :: "'e"
    and appeared :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "appeared dead living"
  shows "\<not> ((\<forall> s p. \<not> appeared s p))"
  using assms by blast

lemma a_temporary_appearance_by_special_permission_is_consistent_with_a_persistent_final_assignment:
  fixes soul assignedSite elsewhere :: "'e"
    and assigned appearsAt :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and speciallyPermitted :: "'e \<Rightarrow> bool"
  assumes "assigned soul assignedSite"
      "speciallyPermitted soul"
      "(\<forall> s. speciallyPermitted s \<longrightarrow> appearsAt s elsewhere)"
      "assignedSite \<noteq> elsewhere"
  shows "(\<exists> p q. p \<noteq> q \<and> assigned soul p \<and> appearsAt soul q)"
  using assms by blast

lemma ability_to_appear_when_willed_does_not_guarantee_an_appearance_on_an_occasion_the_soul_does_not_will:
  fixes occasion :: "'e"
    and chooses appears :: "'e \<Rightarrow> bool"
  assumes "(\<forall> t. appears t \<longrightarrow> chooses t)"
      "\<not> chooses occasion"
  shows "\<not> appears occasion"
  using assms by blast

lemma a_passage_about_definitive_departure_allows_the_distinct_possibility_of_temporary_departure:
  fixes soul :: "'e"
    and lostAssignment appearedForATime :: "'e \<Rightarrow> bool"
  assumes "\<not> lostAssignment soul \<and> appearedForATime soul"
  shows "\<not> ((\<forall> s. appearedForATime s \<longrightarrow> lostAssignment s))"
  using assms by blast

lemma a_bishops_assigned_chair_distinguishes_the_continuance_of_honor_from_occupying_its_place:
  fixes bishop chair :: "'e"
    and assigned sits :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and retainsHonor :: "'e \<Rightarrow> bool"
  assumes "assigned bishop chair \<and> \<not> sits bishop chair"
      "(\<forall> p. assigned p chair \<longrightarrow> retainsHonor p)"
  shows "retainsHonor bishop \<and> \<not> sits bishop chair"
  using assms by blast

lemma reachability_of_each_place_at_some_time_does_not_entail_simultaneous_presence_at_every_place:
 "(\<forall>p::bool. \<exists>t::bool. t = p) \<and> \<not> (\<exists>t::bool. \<forall>p::bool. t = p)"
 by auto

lemma an_office_assigned_to_angels_cannot_be_transferred_to_all_human_souls_from_the_shared_predicate_of_spirituality:
  fixes angel soul :: "'e"
    and spiritual assignedOffice :: "'e \<Rightarrow> bool"
  assumes "spiritual angel \<and> assignedOffice angel"
      "spiritual soul \<and> \<not> assignedOffice soul"
  shows "\<not> ((\<forall> s. spiritual s \<longrightarrow> assignedOffice s)) \<and> angel \<noteq> soul"
  using assms by auto

lemma the_dream_of_a_living_person_supplies_a_counterexample_to_inference_from_appearance_to_personal_presence:
  fixes dreamer friend :: "'e"
    and appearsTo presentTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "appearsTo friend dreamer \<and> \<not> presentTo friend dreamer"
  shows "\<not> ((\<forall> x y. appearsTo x y \<longrightarrow> presentTo x y))"
  using assms by blast

lemma opposite_evaluations_of_two_descriptions_distinguish_the_descriptions_without_settling_whether_they_coapply:
  fixes bosom inferi :: "'e"
    and favorableDescription :: "'e \<Rightarrow> bool"
  assumes "favorableDescription bosom \<and> \<not> favorableDescription inferi"
  shows "bosom \<noteq> inferi"
  using assms by auto

lemma the_state_attributed_to_nebridius_is_distinct_from_a_state_in_which_vision_of_god_is_absent:
  fixes nebridius earlierState :: "'e"
    and seesGod :: "'e \<Rightarrow> bool"
  assumes "seesGod nebridius"
      "\<not> seesGod earlierState"
  shows "nebridius \<noteq> earlierState"
  using assms by auto

lemma the_liturgical_prayer_distinguishes_its_requested_end_from_an_end_for_which_the_church_does_not_pray:
  fixes bosom inferi :: "'e"
    and prayedFor :: "'e \<Rightarrow> bool"
  assumes "prayedFor bosom \<and> \<not> prayedFor inferi"
  shows "bosom \<noteq> inferi"
  using assms by auto

lemma the_gloss_and_lazarus_agree_on_a_pre_christian_case_that_can_receive_both_designations:
  fixes lazarus :: "'e"
    and inBosom amongEarlierDead :: "'e \<Rightarrow> bool"
  assumes "inBosom lazarus"
      "amongEarlierDead lazarus"
  shows "(\<exists> s. inBosom s \<and> amongEarlierDead s)"
  using assms by blast

lemma the_argument_from_jacob_to_abraham_uses_a_shared_historical_condition:
  fixes jacob abraham :: "'e"
    and earlierFather assignedToInferi :: "'e \<Rightarrow> bool"
  assumes "assignedToInferi jacob"
      "earlierFather jacob \<and> earlierFather abraham"
      "(\<forall> x y. earlierFather x \<longrightarrow> earlierFather y \<longrightarrow> assignedToInferi x \<longrightarrow> assignedToInferi y)"
  shows "assignedToInferi abraham"
  using assms by blast

lemma overlap_before_christ_and_divergence_afterward_rule_out_essential_identity_of_the_two_descriptions:
  fixes earlier later :: "'e"
    and repose lacksFinalVision :: "'e \<Rightarrow> bool"
  assumes "repose earlier \<and> lacksFinalVision earlier"
      "repose later \<and> \<not> lacksFinalVision later"
  shows "((\<exists> x. repose x \<and> lacksFinalVision x)) \<and> \<not> ((\<forall> x. repose x \<longleftrightarrow> lacksFinalVision x))"
  using assms by blast

lemma the_same_condition_can_be_favorable_under_one_aspect_and_defective_under_another:
  fixes former :: "'e"
    and rests lacksFulfillment :: "'e \<Rightarrow> bool"
  assumes "rests former \<and> lacksFulfillment former"
  shows "\<not> ((\<forall> x. rests x \<longrightarrow> \<not> lacksFulfillment x))"
  using assms by blast

lemma the_presence_of_divine_vision_separates_the_later_repose_from_the_earlier_exclusion:
  fixes later former :: "'e"
    and repose seesGod :: "'e \<Rightarrow> bool"
  assumes "repose later \<and> seesGod later"
      "repose former \<and> \<not> seesGod former"
  shows "repose later \<and> repose former \<and> later \<noteq> former"
  using assms by auto

end
