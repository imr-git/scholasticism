theory Aquinas_SupplementAffinityAndJudgment
  imports Aquinas_SupplementIteratedAffinity
begin

lemma a_weaker_kind_of_relationship_has_a_shorter_degree_range_only_if_strength_controls_the_extent_of_the_prohibition:
  fixes affinity blood :: "'e"
    and strength reach :: "'e \<Rightarrow> nat"
  assumes "strength affinity < strength blood"
      "(\<forall> x y. strength x < strength y \<longrightarrow> reach x < reach y)"
  shows "reach affinity < reach blood"
  using assms by blast

lemma the_levirate_case_would_prove_a_general_difference_only_if_the_case_were_unqualified_and_the_later_law_repeated_it:
  fixes widow sister :: "'e"
    and oldPermission newPermission :: "'e \<Rightarrow> bool"
  assumes "oldPermission widow \<and> \<not> oldPermission sister"
      "(\<forall> x. newPermission x \<longleftrightarrow> oldPermission x)"
  shows "newPermission widow \<and> \<not> newPermission sister"
  using assms by blast

lemma one_identical_limit_yields_equivalent_assessments_when_the_affinal_degree_is_inherited_from_the_blood_degree:
  fixes bloodDegree affinalDegree limit :: "nat"
  assumes "affinalDegree = bloodDegree"
  shows "affinalDegree \<le> limit \<longleftrightarrow> bloodDegree \<le> limit"
  using assms by simp

lemma a_difference_of_kind_can_coexist_with_the_same_degree:
  fixes kin affine :: "'e"
    and kind degree :: "'e \<Rightarrow> nat"
  assumes "kind kin \<noteq> kind affine"
      "degree kin = degree affine"
  shows "((\<exists> x y. degree x = degree y \<and> kind x \<noteq> kind y))"
  using assms by blast

lemma the_right_to_continue_a_deceased_brothers_line_does_not_extend_to_the_case_where_he_left_children:
  fixes childless withChildren :: "'e"
    and diedChildless allowedForLineage :: "'e \<Rightarrow> bool"
  assumes "diedChildless childless \<and> \<not> diedChildless withChildren"
      "(\<forall> x. allowedForLineage x \<longleftrightarrow> diedChildless x)"
  shows "allowedForLineage childless \<and> \<not> allowedForLineage withChildren"
  using assms by blast

lemma an_ecclesial_celebration_would_establish_indissolubility_in_ignorance_only_if_every_human_judgment_in_it_were_correct:
  fixes union :: "'e"
    and celebrated joinedByGod maySeparate :: "'e \<Rightarrow> bool"
  assumes "celebrated union"
      "(\<forall> x. celebrated x \<longrightarrow> joinedByGod x)"
      "(\<forall> x. joinedByGod x \<longrightarrow> \<not> maySeparate x)"
  shows "\<not> maySeparate union"
  using assms by blast

lemma the_property_analogy_applies_only_if_prescription_can_create_marital_capacity:
  fixes longPossession longCohabitation :: "'e"
    and prolonged validates :: "'e \<Rightarrow> bool"
  assumes "prolonged longPossession \<and> validates longPossession"
      "prolonged longCohabitation"
      "(\<forall> x y. prolonged x \<longrightarrow> validates x \<longrightarrow> prolonged y \<longrightarrow> validates y)"
  shows "validates longCohabitation"
  using assms by blast

lemma the_judgment_against_one_of_two_brothers_affects_the_other_only_if_similar_facts_automatically_transfer_a_judicial_decision:
  fixes first second :: "'e"
    and similarFacts :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and separatedByJudgment :: "'e \<Rightarrow> bool"
  assumes "similarFacts first second"
      "separatedByJudgment first"
      "(\<forall> x y. similarFacts x y \<longrightarrow> separatedByJudgment x \<longrightarrow> separatedByJudgment y)"
  shows "separatedByJudgment second"
  using assms by blast

lemma proof_of_an_antecedent_diriment_ground_can_trigger_the_historical_judgment_despite_an_apparent_marriage:
  fixes union :: "'e"
    and apparentlyContracted provedImpediment toBeSeparated :: "'e \<Rightarrow> bool"
  assumes "apparentlyContracted union"
      "provedImpediment union"
      "(\<forall> x. provedImpediment x \<longrightarrow> toBeSeparated x)"
  shows "apparentlyContracted union \<and> toBeSeparated union"
  using assms by blast

lemma excuse_for_factual_ignorance_at_celebration_and_a_later_judgment_on_proof_of_the_impediment_are_compatible:
  fixes early later :: "'e"
    and unknowinglyErrs excused proved mustSeparate :: "'e \<Rightarrow> bool"
  assumes "unknowinglyErrs early"
      "proved later"
      "(\<forall> t. unknowinglyErrs t \<longrightarrow> excused t)"
      "(\<forall> t. proved t \<longrightarrow> mustSeparate t)"
  shows "excused early \<and> mustSeparate later"
  using assms by blast

lemma an_enduring_legal_defect_cannot_be_cured_by_duration_under_the_sources_restriction_on_prescription:
  fixes union :: "'e"
    and ongoingWrong establishedByPrescription :: "'e \<Rightarrow> bool"
  assumes "ongoingWrong union"
      "(\<forall> x. establishedByPrescription x \<longrightarrow> \<not> ongoingWrong x)"
  shows "\<not> establishedByPrescription union"
  using assms by blast

datatype evidence_of_marital_impediment = CertainImpediment | OpinionOfImpediment | NeitherEvidence
fun historical_direction_in_conscience :: "evidence_of_marital_impediment \<Rightarrow> bool \<times> bool" where
 "historical_direction_in_conscience CertainImpediment = (False, False)" |
 "historical_direction_in_conscience OpinionOfImpediment = (False, True)" |
 "historical_direction_in_conscience NeitherEvidence = (True, True)"
lemma certainty_opinion_and_absence_of_either_give_three_distinct_directions_in_the_authors_forum_of_conscience:
 "historical_direction_in_conscience CertainImpediment = (False, False) \<and>
  historical_direction_in_conscience OpinionOfImpediment = (False, True) \<and>
  historical_direction_in_conscience NeitherEvidence = (True, True)"
 by simp

lemma absence_of_an_undertaking_to_suffer_retaliation_excludes_an_accusation_only_if_every_accusation_is_personal_and_penal:
  fixes proceeding :: "'e"
    and penalUndertaking accusation :: "'e \<Rightarrow> bool"
  assumes "\<not> penalUndertaking proceeding"
      "(\<forall> x. accusation x \<longrightarrow> penalUndertaking x)"
  shows "\<not> accusation proceeding"
  using assms by blast

lemma exclusion_of_an_outside_informant_disproves_the_label_of_accusation_only_if_every_accusation_must_hear_outsiders_unconditionally:
  fixes proceeding :: "'e"
    and outsidersUnconditionallyHeard accusation :: "'e \<Rightarrow> bool"
  assumes "\<not> outsidersUnconditionallyHeard proceeding"
      "(\<forall> x. accusation x \<longrightarrow> outsidersUnconditionallyHeard x)"
  shows "\<not> accusation proceeding"
  using assms by blast

lemma the_absence_of_a_charge_before_marriage_transfers_only_if_increased_ease_of_separation_guarantees_an_accusation:
  fixes betrothal marriage :: "'e"
    and canAccuse :: "'e \<Rightarrow> bool"
  assumes "\<not> canAccuse betrothal"
      "canAccuse marriage \<longrightarrow> canAccuse betrothal"
  shows "\<not> canAccuse marriage"
  using assms by blast

lemma delay_in_filing_would_disprove_the_use_of_accusation_only_if_delay_never_affected_who_may_be_heard:
  fixes caseAtIssue :: "'e"
    and barredForSilence accusation :: "'e \<Rightarrow> bool"
  assumes "barredForSilence caseAtIssue"
      "(\<forall> x. accusation x \<longrightarrow> \<not> barredForSilence x)"
  shows "\<not> accusation caseAtIssue"
  using assms by blast

lemma a_proven_unlawful_union_falls_under_the_stated_principle_that_unlawful_acts_may_be_accused:
  fixes union :: "'e"
    and unlawful openToChallenge :: "'e \<Rightarrow> bool"
  assumes "unlawful union"
      "(\<forall> x. unlawful x \<longrightarrow> openToChallenge x)"
  shows "openToChallenge union"
  using assms by blast

lemma a_challenge_to_an_act_can_specify_the_person_the_marriage_and_the_alleged_ground_without_imposing_a_penal_pledge:
  fixes claimant :: "'e"
    and union :: "'f"
    and obstacle :: "'g"
    and identifies :: "'e \<Rightarrow> 'f \<Rightarrow> 'g \<Rightarrow> bool"
    and mustPledgePenalty :: "'e \<Rightarrow> bool"
  assumes "identifies claimant union obstacle"
      "\<not> mustPledgePenalty claimant"
  shows "(\<exists> x y z. identifies x y z \<and> \<not> mustPledgePenalty x)"
  using assms by blast

lemma absence_of_a_kindred_witness_and_a_silent_family_can_ground_suspicion_of_an_outsider_without_universally_excluding_outsiders:
  fixes unsupported supported :: "'e"
    and outsider canProveThroughFamily admissible :: "'e \<Rightarrow> bool"
  assumes "outsider unsupported \<and> \<not> canProveThroughFamily unsupported \<and> \<not> admissible unsupported"
      "outsider supported \<and> canProveThroughFamily supported \<and> admissible supported"
  shows "((\<exists> x. outsider x \<and> \<not> admissible x)) \<and> ((\<exists> x. outsider x \<and> admissible x))"
  using assms by blast

lemma an_obstacle_can_be_reported_before_marriage_even_when_no_existing_marriage_can_yet_be_accused:
  fixes betrothed :: "'e"
    and existingMarriage mayChallenge mayWarn :: "'e \<Rightarrow> bool"
  assumes "\<not> existingMarriage betrothed"
      "(\<forall> x. mayChallenge x \<longrightarrow> existingMarriage x)"
      "mayWarn betrothed"
  shows "mayWarn betrothed \<and> \<not> mayChallenge betrothed"
  using assms by blast

datatype explanation_of_earlier_silence =
 AbsentFromDiocese | DisablingIllness | TooYoung | OtherLegitimateObstacle | NoEarlierObstacle
fun hears_late_challenger :: "explanation_of_earlier_silence \<Rightarrow> bool \<Rightarrow> bool \<Rightarrow> bool" where
 "hears_late_challenger NoEarlierObstacle learned noMalice = (learned \<and> noMalice)" |
 "hears_late_challenger AbsentFromDiocese learned noMalice = True" |
 "hears_late_challenger DisablingIllness learned noMalice = True" |
 "hears_late_challenger TooYoung learned noMalice = True" |
 "hears_late_challenger OtherLegitimateObstacle learned noMalice = True"
lemma the_reported_decretal_allows_a_late_challenge_after_excused_silence_or_a_sworn_later_discovery:
 "hears_late_challenger AbsentFromDiocese False False \<and> hears_late_challenger DisablingIllness False False \<and>
  hears_late_challenger TooYoung False False \<and> hears_late_challenger OtherLegitimateObstacle False False \<and>
  (\<forall>learned noMalice. hears_late_challenger NoEarlierObstacle learned noMalice \<longleftrightarrow> learned \<and> noMalice)"
 by simp

lemma the_objectors_comparison_of_witness_lists_presupposes_unrestricted_admissibility_of_qualified_outsiders:
  fixes outsider :: "'e"
    and unexceptionable admitted :: "'e \<Rightarrow> bool"
  assumes "unexceptionable outsider"
      "\<not> admitted outsider"
  shows "\<not> ((\<forall> x. unexceptionable x \<longrightarrow> admitted x))"
  using assms by blast

lemma grounds_for_suspecting_partisanship_would_exclude_every_relative_only_if_every_relative_were_suspect_on_the_relevant_facts:
  fixes relative :: "'e"
    and biased acceptable :: "'e \<Rightarrow> bool"
  assumes "biased relative"
      "(\<forall> x. biased x \<longrightarrow> \<not> acceptable x)"
  shows "\<not> acceptable relative"
  using assms by blast

lemma the_duplicate_role_objection_transfers_the_prohibition_from_property_cases_to_marital_cases_only_under_a_monotonic_procedural_rule:
  fixes property marriage :: "'e"
    and favored :: "'e \<Rightarrow> nat"
    and combinedRoles :: "'e \<Rightarrow> bool"
  assumes "favored property < favored marriage"
      "\<not> combinedRoles property"
      "(\<forall> x y. favored x < favored y \<longrightarrow> combinedRoles y \<longrightarrow> combinedRoles x)"
  shows "\<not> combinedRoles marriage"
  using assms by blast

lemma a_judge_who_needs_warrant_for_a_doubtful_fact_has_a_reason_to_receive_the_testimony_that_supplies_it:
  fixes caseAtIssue :: "'e"
    and needsEvidence witnessesCanSupply mayReceiveWitnesses :: "'e \<Rightarrow> bool"
  assumes "needsEvidence caseAtIssue"
      "witnessesCanSupply caseAtIssue"
      "(\<forall> x. needsEvidence x \<longrightarrow> witnessesCanSupply x \<longrightarrow> mayReceiveWitnesses x)"
  shows "mayReceiveWitnesses caseAtIssue"
  using assms by blast

datatype special_marriage_procedure = CombinedAccuserWitness | CalumnyOathOmitted | RelativeTestimony |
 ContumacyBeforeJoinder | HearsayPermitted | WitnessesAfterPublication
definition historical_procedure_list :: "special_marriage_procedure list" where
 "historical_procedure_list = [CombinedAccuserWitness, CalumnyOathOmitted, RelativeTestimony,
    ContumacyBeforeJoinder, HearsayPermitted, WitnessesAfterPublication]"
lemma the_six_reported_procedural_exceptions_include_dual_roles_relative_witnesses_and_later_testimony:
 "length historical_procedure_list = 6 \<and> (\<forall>feature. feature \<in> set historical_procedure_list)"
proof -
 have "feature \<in> set historical_procedure_list" for feature
  by (cases feature) (simp_all add: historical_procedure_list_def)
 then show ?thesis by (simp add: historical_procedure_list_def)
qed

end
