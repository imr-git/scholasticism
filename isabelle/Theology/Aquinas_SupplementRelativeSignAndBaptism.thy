theory Aquinas_SupplementRelativeSignAndBaptism
  imports Aquinas_SupplementMaritalSignAndOrders
begin

lemma a_rule_about_personal_defects_applies_to_a_partner_relative_qualification_only_if_the_two_bearers_are_interchangeable:
  fixes self partner :: "'e"
    and historyOfPerson followsUnderRule :: "'e \<Rightarrow> bool"
  assumes "historyOfPerson self \<and> historyOfPerson partner"
      "\<not> followsUnderRule self"
      "followsUnderRule partner \<longrightarrow> followsUnderRule self"
  shows "\<not> followsUnderRule partner \<and> historyOfPerson partner"
  using assms by blast

lemma an_earlier_and_a_later_union_with_the_same_person_do_not_provide_two_distinct_partners:
  fixes earlierPartner spouse :: "'e"
  assumes "earlierPartner = spouse"
  shows "\<not> ((\<exists> p. p = earlierPartner \<and> p \<noteq> spouse))"
  using assms by auto

lemma ignorance_of_a_fact_excludes_the_historical_disqualification_only_if_the_disqualification_requires_voluntary_fault:
  fixes candidate :: "'e"
    and knowsCircumstance liableToHistoricalBar :: "'e \<Rightarrow> bool"
  assumes "\<not> knowsCircumstance candidate"
      "(\<forall> x. liableToHistoricalBar x \<longrightarrow> knowsCircumstance x)"
  shows "\<not> liableToHistoricalBar candidate"
  using assms by blast

lemma a_later_offense_of_the_partner_cannot_by_itself_establish_a_formal_feature_of_the_candidates_earlier_marital_act:
  fixes candidate partner :: "'e"
    and commitsLaterOffense :: "'e \<Rightarrow> bool"
    and candidatePerformedFurtherAct :: "'e \<Rightarrow> bool"
  assumes "commitsLaterOffense partner"
      "\<not> candidatePerformedFurtherAct candidate"
  shows "\<not> (commitsLaterOffense partner \<longrightarrow> candidatePerformedFurtherAct candidate)"
  using assms by blast

lemma the_rule_attributed_to_gregory_makes_the_specified_case_a_disciplinary_bar_to_admission:
  fixes candidate :: "'e"
    and coveredByGregoriana authorizedAdmission :: "'e \<Rightarrow> bool"
  assumes "coveredByGregoriana candidate"
      "(\<forall> x. coveredByGregoriana x \<longrightarrow> \<not> authorizedAdmission x)"
  shows "\<not> authorizedAdmission candidate"
  using assms by blast

definition partner_relative_sign_condition :: "bool \<Rightarrow> bool \<Rightarrow> bool" where
 "partner_relative_sign_condition own_history partner_history = partner_history"
lemma a_marital_action_specified_by_its_other_term_can_vary_with_that_partner_while_the_candidates_own_history_is_fixed:
 "(partner_relative_sign_condition False partner_history = partner_relative_sign_condition True partner_history) \<and>
  partner_relative_sign_condition own_history False \<noteq> partner_relative_sign_condition own_history True"
 by (simp add: partner_relative_sign_condition_def)

lemma under_the_authors_preferred_single_partner_test_identity_of_the_earlier_partner_defeats_the_alleged_plurality:
  fixes former spouse :: "'e"
    and divisionInPartners :: "bool"
  assumes "former = spouse"
      "divisionInPartners \<longrightarrow> former \<noteq> spouse"
  shows "\<not> divisionInPartners"
  using assms by blast

lemma a_qualification_based_on_an_external_feature_of_the_sign_does_not_require_knowledge_of_that_feature_when_the_law_requires_no_guilty_intention:
  fixes candidate :: "'e"
    and signAsDescribed knowsFeature administrativeBar :: "'e \<Rightarrow> bool"
  assumes "signAsDescribed candidate"
      "\<not> knowsFeature candidate"
      "(\<forall> x. signAsDescribed x \<longrightarrow> administrativeBar x)"
  shows "administrativeBar candidate \<and> \<not> knowsFeature candidate"
  using assms by blast

lemma a_partner_s_later_act_and_the_candidates_subsequent_marital_act_are_distinct_conditions_under_the_preferred_historical_rule:
  fixes earlier later :: "'e"
    and candidateActsAfterwards historicalResult :: "'e \<Rightarrow> bool"
  assumes "\<not> candidateActsAfterwards earlier"
      "candidateActsAfterwards later"
      "(\<forall> x. historicalResult x \<longleftrightarrow> candidateActsAfterwards x)"
  shows "\<not> historicalResult earlier \<and> historicalResult later"
  using assms by blast

lemma jeromes_reported_view_would_clear_the_candidate_only_if_the_relevant_bar_is_interpreted_as_removed_by_baptism:
  fixes candidate :: "'e"
    and baptizedAfterEarlierUnion freeOfRelevantBar :: "'e \<Rightarrow> bool"
  assumes "baptizedAfterEarlierUnion candidate"
      "(\<forall> x. baptizedAfterEarlierUnion x \<longrightarrow> freeOfRelevantBar x)"
  shows "freeOfRelevantBar candidate"
  using assms by blast

lemma an_effect_graver_than_a_second_effect_does_not_itself_give_an_agent_power_to_remove_both:
  fixes guilt irregularity :: "'e"
    and gravity :: "'e \<Rightarrow> nat"
    and baptismRemoves :: "'e \<Rightarrow> bool"
  assumes "gravity irregularity < gravity guilt"
      "baptismRemoves guilt"
      "\<not> baptismRemoves irregularity"
  shows "\<not> ((\<forall> x y. gravity x < gravity y \<longrightarrow> baptismRemoves y \<longrightarrow> baptismRemoves x))"
  using assms by blast

lemma calling_a_status_a_penalty_is_insufficient_to_put_it_under_a_rule_for_penalties_imposed_for_sin:
  fixes status :: "'e"
    and followsHistoricalAct removedAtBaptism :: "'e \<Rightarrow> bool"
  assumes "followsHistoricalAct status"
      "(\<forall> x. followsHistoricalAct x \<longrightarrow> removedAtBaptism x)"
  shows "removedAtBaptism status"
  using assms by blast

lemma spiritual_conformity_would_erase_a_feature_of_bodily_history_only_if_the_two_respects_were_assimilated:
  fixes candidate :: "'e"
    and conformsInMind undisruptedHistory :: "'e \<Rightarrow> bool"
  assumes "conformsInMind candidate"
      "(\<forall> x. conformsInMind x \<longrightarrow> undisruptedHistory x)"
  shows "undisruptedHistory candidate"
  using assms by blast

lemma greater_dignity_of_a_later_rite_does_not_imply_an_earlier_rites_specialized_effect_without_a_transfer_rule:
  fixes earlier later :: "'e"
    and rankOf :: "'e \<Rightarrow> nat"
    and removesThisDisability :: "'e \<Rightarrow> bool"
  assumes "rankOf earlier < rankOf later"
      "removesThisDisability earlier"
      "(\<forall> x y. rankOf x < rankOf y \<longrightarrow> removesThisDisability x \<longrightarrow> removesThisDisability y)"
  shows "removesThisDisability later"
  using assms by blast

lemma augustines_argument_depends_on_an_unchanged_marital_history_serving_as_a_sign_apart_from_guilt:
  fixes candidate :: "'e"
    and priorUnionRemains priorGuiltRemains :: "'e \<Rightarrow> bool"
  assumes "priorUnionRemains candidate \<and> \<not> priorGuiltRemains candidate"
  shows "\<not> ((\<forall> x. priorUnionRemains x \<longrightarrow> priorGuiltRemains x))"
  using assms by blast

lemma the_analogy_from_the_ancient_rite_for_virgins_uses_a_bodily_history_that_baptism_does_not_rewrite:
  fixes person :: "'e"
    and baptized previousBodilyHistory :: "'e \<Rightarrow> bool"
  assumes "baptized person \<and> previousBodilyHistory person"
  shows "\<not> ((\<forall> x. baptized x \<longrightarrow> \<not> previousBodilyHistory x))"
  using assms by blast

lemma increased_ease_of_dispensation_and_absence_of_any_bar_are_independent_claims:
  fixes candidate :: "'e"
    and easierDispensation barStillApplies :: "'e \<Rightarrow> bool"
  assumes "easierDispensation candidate \<and> barStillApplies candidate"
  shows "\<not> ((\<forall> x. easierDispensation x \<longrightarrow> \<not> barStillApplies x))"
  using assms by blast

lemma absence_of_ordained_power_over_a_particular_effect_blocks_the_inference_from_the_size_of_another_effect:
  fixes irregularity :: "'e"
    and orderedTo removes :: "'e \<Rightarrow> bool"
  assumes "\<not> orderedTo irregularity"
      "(\<forall> x. removes x \<longrightarrow> orderedTo x)"
  shows "\<not> removes irregularity"
  using assms by blast

lemma remission_of_an_imposed_penalty_does_not_logically_restore_a_prior_bodily_state:
  fixes baptizedPerson :: "'e"
    and imposedPenaltyRemoved earlierStateRestored :: "'e \<Rightarrow> bool"
  assumes "imposedPenaltyRemoved baptizedPerson \<and> \<not> earlierStateRestored baptizedPerson"
  shows "\<not> ((\<forall> x. imposedPenaltyRemoved x \<longrightarrow> earlierStateRestored x))"
  using assms by blast

lemma conformity_in_virtue_does_not_imply_a_retroactive_change_in_a_marital_history:
  fixes candidate :: "'e"
    and conformsInVirtue priorHistoryChanged :: "'e \<Rightarrow> bool"
  assumes "conformsInVirtue candidate \<and> \<not> priorHistoryChanged candidate"
  shows "\<not> ((\<forall> x. conformsInVirtue x \<longrightarrow> priorHistoryChanged x))"
  using assms by blast

lemma two_rites_can_differ_in_their_assigned_effects_when_the_first_targets_a_transient_disability_and_the_second_has_a_different_end:
  fixes oldRite baptism :: "'e"
    and targetsTransientDisability :: "'e \<Rightarrow> bool"
  assumes "targetsTransientDisability oldRite"
      "\<not> targetsTransientDisability baptism"
  shows "oldRite \<noteq> baptism"
  using assms by auto

end
