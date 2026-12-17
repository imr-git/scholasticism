theory Questions_Coincidences_And_Limits_Of_Inference_Disputed
  imports What_Evidence_For_A_Future_Event_Can_Show_Disputed
begin

lemma marks_report_that_christ_asked_a_question_does_not_by_itself_make_him_a_seeker_of_hidden_guidance:
  fixes asksQuestion seeksInformationFromSource :: "'a \<Rightarrow> bool"
    and questionInMark :: "'a"
  assumes "asksQuestion questionInMark"
    "\<not> seeksInformationFromSource questionInMark"
  shows "\<not> (\<forall> a. asksQuestion a \<longrightarrow> seeksInformationFromSource a)"
  using assms by blast

lemma the_narrative_of_sauls_request_would_authorize_it_only_if_the_response_established_approval:
  fixes receivesResponse approvedMeans :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "receivesResponse request"
    "\<not> approvedMeans request"
  shows "\<not> (\<forall> a. receivesResponse a \<longrightarrow> approvedMeans a)"
  using assms by blast

lemma the_usefulness_of_a_truth_leaves_open_whether_the_source_may_be_consulted:
  fixes usefulInformation authorizedSource :: "'a \<Rightarrow> bool"
    and proposed :: "'a"
  assumes "usefulInformation proposed"
    "\<not> authorizedSource proposed"
  shows "\<not> (\<forall> a. usefulInformation a \<longrightarrow> authorizedSource a)"
  using assms by blast

lemma the_prohibition_in_deuteronomy_is_a_premise_about_the_kind_of_consultation:
  fixes prohibitedConsultation lawful :: "'a \<Rightarrow> bool"
    and instanceOfAppeal :: "'a"
  assumes "prohibitedConsultation instanceOfAppeal"
    "\<forall> a. prohibitedConsultation a \<longrightarrow> \<not> lawful a"
  shows "\<not> lawful instanceOfAppeal"
  using assms by blast

lemma bedes_reading_makes_the_question_disclose_something_to_bystanders_that_the_questioner_already_knows:
  fixes knows learns :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and christ listener :: "'p"
    and fact :: "'t"
  assumes "knows christ fact"
    "learns listener fact"
    "\<forall> p t. learns p t \<longrightarrow> \<not> knows p t"
  shows "knows christ fact \<and> listener \<noteq> christ"
  using assms by auto

lemma augustines_two_readings_of_samuel_both_leave_sauls_chosen_means_without_the_power_claimed_for_them:
  fixes byDivinePermission appearanceOnly underSaulsControl :: "'n \<Rightarrow> bool"
    and narrative :: "'n"
  assumes "byDivinePermission narrative \<or> appearanceOnly narrative"
    "\<forall> n. byDivinePermission n \<longrightarrow> \<not> underSaulsControl n"
    "\<forall> n. appearanceOnly n \<longrightarrow> \<not> underSaulsControl n"
  shows "\<not> underSaulsControl narrative"
  using assms by blast

lemma in_aquinass_ordering_a_temporal_gain_cannot_justify_the_spiritual_harm_the_proposed_means_would_involve:
  fixes temporalBenefit spiritualHarm justifiedByGain :: "'a \<Rightarrow> bool"
    and appeal :: "'a"
  assumes "temporalBenefit appeal"
    "spiritualHarm appeal"
    "\<forall> a. temporalBenefit a \<longrightarrow> spiritualHarm a \<longrightarrow> \<not> justifiedByGain a"
  shows "temporalBenefit appeal \<and> \<not> justifiedByGain appeal"
  using assms by blast

lemma permission_to_infer_effects_from_causes_requires_the_predicted_effect_to_lie_within_the_cause_in_question:
  fixes inRangeOfCause canInferFromCause :: "'e \<Rightarrow> bool"
    and proposedOutcome :: "'e"
  assumes "inRangeOfCause proposedOutcome"
    "\<forall> e. inRangeOfCause e \<longrightarrow> canInferFromCause e"
  shows "canInferFromCause proposedOutcome"
  using assms by blast

definition finite_forecast_matches :: "nat \<Rightarrow> bool" where
  "finite_forecast_matches trial = (trial < 3)"

lemma several_successful_predictions_do_not_entail_accuracy_in_every_case:
  "finite_forecast_matches 0 \<and> finite_forecast_matches 1 \<and> finite_forecast_matches 2 \<and>
   \<not> (\<forall>trial. finite_forecast_matches trial)"
  unfolding finite_forecast_matches_def by auto

lemma absence_of_an_express_invocation_does_not_establish_that_a_celestial_observation_determines_the_outcome:
  fixes sky :: "'w \<Rightarrow> 's"
    and choice :: "'w \<Rightarrow> bool"
    and first second :: "'w"
  assumes "sky first = sky second"
    "choice first \<noteq> choice second"
  shows "\<not> determined_by sky choice"
  using assms by (rule the_same_heavens_do_not_determine_opposite_free_choices)

lemma augustines_recollection_distinguishes_consultation_of_astrologers_from_the_presence_of_a_sacrifice:
  fixes censuredInConfessions involvedSacrifice :: "'a \<Rightarrow> bool"
    and consultation :: "'a"
  assumes "censuredInConfessions consultation"
    "\<not> involvedSacrifice consultation"
  shows "\<not> (\<forall> a. censuredInConfessions a \<longrightarrow> involvedSacrifice a)"
  using assms by blast

lemma an_inclination_followed_by_many_can_fail_to_determine_the_particular_person_who_moderates_it:
  fixes sharesInclination followsInclination :: "'p \<Rightarrow> bool"
    and reflectivePerson :: "'p"
  assumes "sharesInclination reflectivePerson"
    "\<not> followsInclination reflectivePerson"
  shows "\<not> (\<forall> p. sharesInclination p \<longrightarrow> followsInclination p)"
  using assms by blast

lemma jobs_account_of_instruction_in_a_dream_can_supply_a_limited_authorized_instance:
  fixes divineInstruction mayAttend :: "'d \<Rightarrow> bool"
    and vision :: "'d"
  assumes "divineInstruction vision"
    "\<forall> d. divineInstruction d \<longrightarrow> mayAttend d"
  shows "\<exists> d. divineInstruction d \<and> mayAttend d"
  using assms by blast

lemma the_examples_of_joseph_and_daniel_witness_particular_dream_interpretations:
  fixes interpreted receivedAsAuthorized :: "'d \<Rightarrow> bool"
    and pharaohsDream :: "'d"
  assumes "interpreted pharaohsDream"
    "receivedAsAuthorized pharaohsDream"
  shows "\<not> (\<forall> d. interpreted d \<longrightarrow> \<not> receivedAsAuthorized d)"
  using assms by blast

lemma a_dream_may_contribute_to_its_own_apparent_fulfillment_through_a_later_choice:
  fixes prompts influences undertakenBecause :: "'d \<Rightarrow> 'a \<Rightarrow> bool"
    and dream :: "'d"
    and act :: "'a"
  assumes "prompts dream act"
    "\<forall> d a. prompts d a \<longrightarrow> influences d a"
    "\<forall> d a. influences d a \<longrightarrow> undertakenBecause d a"
  shows "undertakenBecause dream act"
  using assms by (rule a_dream_can_help_cause_a_later_action)

lemma the_prohibition_of_dream_observance_requires_identifying_the_observance_at_issue:
  fixes forbiddenObservance legitimate :: "'d \<Rightarrow> bool"
    and caseInDeuteronomy :: "'d"
  assumes "forbiddenObservance caseInDeuteronomy"
    "\<forall> d. forbiddenObservance d \<longrightarrow> \<not> legitimate d"
  shows "\<not> legitimate caseInDeuteronomy"
  using assms by blast

end
