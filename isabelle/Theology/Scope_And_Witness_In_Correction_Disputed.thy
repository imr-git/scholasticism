theory Scope_And_Witness_In_Correction_Disputed
  imports Respect_Fault_And_The_End_Of_Correction_Disputed
begin

lemma the_objections_appeal_to_imitating_god_requires_divine_and_human_disclosure_to_have_the_same_conditions:
  fixes divinePublicWithoutWarning imitableInThatRespect humanlyPermissible :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "divinePublicWithoutWarning act"
    "\<forall> a. divinePublicWithoutWarning a \<longrightarrow> imitableInThatRespect a"
    "\<forall> a. imitableInThatRespect a \<longrightarrow> humanlyPermissible a"
  shows "humanlyPermissible act"
  using assms by blast

lemma the_narratives_challenge_a_universal_sequence_only_if_the_prior_private_warning_was_actually_absent:
  fixes publicCorrection earlierWarning :: "'e \<Rightarrow> bool"
    and episode :: "'e"
  assumes "publicCorrection episode"
    "\<not> earlierWarning episode"
  shows "\<not> (\<forall> e. publicCorrection e \<longrightarrow> earlierWarning e)"
  using assms by blast

lemma an_argument_from_formal_accusation_to_fraternal_disclosure_needs_the_two_procedures_to_share_the_requirement:
  fixes requiresPrivateWarning :: "'r \<Rightarrow> bool"
    and atLeastAsStrict :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and accusation denunciation :: "'r"
  assumes "atLeastAsStrict accusation denunciation"
    "\<not> requiresPrivateWarning accusation"
    "\<forall> a b. atLeastAsStrict a b \<longrightarrow> requiresPrivateWarning b \<longrightarrow> requiresPrivateWarning a"
  shows "\<not> requiresPrivateWarning denunciation"
  using assms by blast

lemma the_objector_uses_monastic_chapter_practice_as_a_counterexample_to_an_unqualified_requirement_of_previous_warning:
  fixes legitimate chapterRemark previouslyWarned :: "'e \<Rightarrow> bool"
    and episode :: "'e"
  assumes "chapterRemark episode \<and> \<not> previouslyWarned episode"
    "\<forall> e. chapterRemark e \<longrightarrow> legitimate e"
  shows "\<not> (\<forall> e. legitimate e \<longrightarrow> previouslyWarned e)"
  using assms by blast

lemma the_objection_from_superiors_orders_presupposes_that_the_order_governs_disclosure_before_private_correction:
  fixes binding requiresImmediateReport mustReportNow :: "'directive \<Rightarrow> bool"
    and order :: "'directive"
  assumes "binding order"
    "requiresImmediateReport order"
    "\<forall> directive. binding directive \<longrightarrow> requiresImmediateReport directive \<longrightarrow> mustReportNow directive"
  shows "mustReportNow order"
  using assms by blast

lemma augustines_reading_of_matthew_treats_avoidable_shame_as_an_obstacle_to_the_neighbors_amendment:
  fixes likelyDefensive worsens aptForAmendment requiredAsRemedy :: "'a \<Rightarrow> bool"
    and disclosure :: "'a"
  assumes "likelyDefensive disclosure"
    "\<forall> a. likelyDefensive a \<longrightarrow> worsens a"
    "\<forall> a. worsens a \<longrightarrow> \<not> aptForAmendment a"
    "\<forall> a. requiredAsRemedy a \<longrightarrow> aptForAmendment a"
  shows "\<not> requiredAsRemedy disclosure"
proof (rule a_remedy_likely_to_worsen_the_fault_fails_its_own_end[where worsens=worsens and aptForAmendment=aptForAmendment])
  show "worsens disclosure" using assms(1,2) by blast
  show "\<forall>a. worsens a \<longrightarrow> \<not> aptForAmendment a" using assms(3) .
  show "\<forall>a. requiredAsRemedy a \<longrightarrow> aptForAmendment a" using assms(4) .
qed

lemma what_is_secret_to_human_observers_is_nevertheless_known_under_the_divine_judgment_premise:
  fixes knows :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and god human :: "'p"
    and hidden :: "'e"
  assumes "\<not> knows human hidden"
    "\<forall> e. knows god e"
  shows "knows god hidden \<and> \<not> (\<forall> e. knows god e \<longrightarrow> knows human e)"
  using assms by blast

lemma a_warning_missing_from_the_writing_is_distinct_from_a_warning_omitted_in_the_event:
  fixes recordsEarlierWarning receivedEarlierWarning :: "'e \<Rightarrow> bool"
    and warned unwarned :: "'e"
  assumes "\<not> recordsEarlierWarning warned \<and> receivedEarlierWarning warned"
    "\<not> recordsEarlierWarning unwarned \<and> \<not> receivedEarlierWarning unwarned"
  shows "(recordsEarlierWarning warned \<longleftrightarrow> recordsEarlierWarning unwarned) \<and> \<not> (receivedEarlierWarning warned \<longleftrightarrow> receivedEarlierWarning unwarned)"
  using assms by blast

lemma a_public_danger_falls_outside_the_case_in_which_a_fault_affects_only_the_person_addressed:
  fixes publicDanger affectsOthers onlyBetweenTwo :: "'e \<Rightarrow> bool"
    and caseAtHand :: "'e"
  assumes "publicDanger caseAtHand"
    "\<forall> e. publicDanger e \<longrightarrow> affectsOthers e"
    "\<forall> e. onlyBetweenTwo e \<longrightarrow> \<not> affectsOthers e"
  shows "\<not> onlyBetweenTwo caseAtHand"
  using assms by blast

lemma a_monastic_reminder_that_costs_no_reputation_is_distinguished_from_disclosure_that_damages_it:
  fixes minorReminder damagesReputation :: "'e \<Rightarrow> bool"
    and lapse accusation :: "'e"
  assumes "minorReminder lapse"
    "\<forall> e. minorReminder e \<longrightarrow> \<not> damagesReputation e"
    "damagesReputation accusation"
  shows "lapse \<noteq> accusation"
  using assms by blast

lemma obedience_to_an_order_preserves_the_divine_precept_governing_the_case:
  fixes contraryToDivineRule mayObey :: "'directive \<Rightarrow> bool"
    and order :: "'directive"
  assumes "contraryToDivineRule order"
    "\<forall> directive. mayObey directive \<longrightarrow> \<not> contraryToDivineRule directive"
  shows "\<not> mayObey order"
  using assms by blast

lemma the_objection_from_betrayal_construes_every_disclosure_to_a_witness_as_betrayal:
  fixes informsWitness betrays permissible :: "'e \<Rightarrow> bool"
    and hearing :: "'e"
  assumes "informsWitness hearing"
    "\<forall> e. informsWitness e \<longrightarrow> betrays e"
    "\<forall> e. betrays e \<longrightarrow> \<not> permissible e"
  shows "\<not> permissible hearing"
  using assms by blast

lemma the_objection_from_self_love_needs_an_identity_of_procedures_for_ones_own_amendment_and_anothers:
  fixes witnessesFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and speaker other :: "'p"
  assumes "\<not> witnessesFor speaker speaker"
    "witnessesFor speaker other \<longrightarrow> witnessesFor speaker speaker"
  shows "\<not> witnessesFor speaker other"
  using assms by blast

lemma the_no_proof_objection_restricts_the_use_of_witnesses_to_proof_of_the_original_hidden_act:
  fixes canProveOriginal usefulWitnesses :: "'e \<Rightarrow> bool"
    and hidden :: "'e"
  assumes "\<not> canProveOriginal hidden"
    "\<forall> e. usefulWitnesses e \<longrightarrow> canProveOriginal e"
  shows "\<not> usefulWitnesses hidden"
  using assms by blast

lemma the_augustinian_sequence_clashes_with_the_intermediate_stage_only_if_telling_the_superior_already_means_telling_the_church:
  fixes before :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and superior witnesses church :: "'s"
  assumes "before superior witnesses"
    "superior = church"
  shows "before church witnesses"
  using assms by simp

lemma matthews_intermediate_witness_stage_places_private_admonition_before_community_disclosure:
  fixes precedes :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and privateAppeal witnesses publicHearing :: "'s"
  assumes "precedes privateAppeal witnesses"
    "precedes witnesses publicHearing"
    "\<forall> x y z. precedes x y \<longrightarrow> precedes y z \<longrightarrow> precedes x z"
  shows "precedes privateAppeal publicHearing"
  using assms by (rule a_limited_hearing_can_form_an_intermediate_stage)

lemma a_forecast_of_worsening_can_defeat_the_witness_stage_after_a_private_attempt_has_failed:
  fixes worsens aptForAmendment requiredAsRemedy :: "'a \<Rightarrow> bool"
    and witnesses :: "'a"
  assumes "worsens witnesses"
    "\<forall> a. worsens a \<longrightarrow> \<not> aptForAmendment a"
    "\<forall> a. requiredAsRemedy a \<longrightarrow> aptForAmendment a"
  shows "\<not> requiredAsRemedy witnesses"
  using assms by (rule a_remedy_likely_to_worsen_the_fault_fails_its_own_end)

lemma the_need_for_others_help_can_differ_between_self_correction_and_assisting_a_neighbor:
  fixes needsWitnessFor :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and one other :: "'p"
  assumes "\<not> needsWitnessFor one one"
    "needsWitnessFor one other"
  shows "one \<noteq> other"
  using assms by metis

lemma witness_to_an_admonition_can_have_a_purpose_even_without_proof_of_the_initial_offense:
  fixes canVerifyFirstOffense canVerifyAdmonition legitimateWitnessRole :: "'e \<Rightarrow> bool"
    and hearing :: "'e"
  assumes "\<not> canVerifyFirstOffense hearing"
    "canVerifyAdmonition hearing"
    "\<forall> e. canVerifyAdmonition e \<longrightarrow> legitimateWitnessRole e"
  shows "\<exists> e. legitimateWitnessRole e \<and> \<not> canVerifyFirstOffense e"
  using assms by blast

lemma telling_the_superior_as_an_individual_helper_can_precede_witnesses_without_preempting_a_public_hearing:
  fixes precedes :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and helper witnesses judge :: "'s"
  assumes "precedes helper witnesses"
    "precedes witnesses judge"
    "\<forall> a b. precedes a b \<longrightarrow> \<not> precedes b a"
  shows "helper \<noteq> judge"
  using assms by blast

end
