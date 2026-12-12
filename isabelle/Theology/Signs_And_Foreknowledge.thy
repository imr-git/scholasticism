theory Signs_And_Foreknowledge
  imports Idolatry_And_Honor
begin

definition determined_by :: "('w \<Rightarrow> 's) \<Rightarrow> ('w \<Rightarrow> bool) \<Rightarrow> bool" where
  "determined_by observation outcome = (\<exists>forecast. \<forall>w. forecast (observation w) = outcome w)"
lemma one_unchanged_observation_cannot_determine_two_opposite_futures:
  assumes "observation first = observation second" "outcome first \<noteq> outcome second"
  shows "\<not> determined_by observation outcome"
  using assms unfolding determined_by_def by metis

lemma claiming_foreknowledge_without_a_sufficient_ground_fits_the_account_of_vain_inquiry:
  fixes seeksBeyondEvidence vainInquiry superstitious :: "'a \<Rightarrow> bool"
    and attempt :: "'a"
  assumes "seeksBeyondEvidence attempt"
    "\<forall> a. seeksBeyondEvidence a \<longrightarrow> vainInquiry a"
    "\<forall> a. vainInquiry a \<longrightarrow> superstitious a"
  shows "superstitious attempt"
  using assms by blast

lemma an_omen_and_a_lot_are_distinguished_by_the_production_of_the_sign:
  fixes explicitlyInvokes producedForConsultation :: "'a \<Rightarrow> bool"
    and omen lot :: "'a"
  assumes "\<not> producedForConsultation omen"
    "producedForConsultation lot"
    "\<not> explicitlyInvokes omen \<and> \<not> explicitlyInvokes lot"
  shows "omen \<noteq> lot \<and> \<not> explicitlyInvokes omen \<and> \<not> explicitlyInvokes lot"
  using assms by metis

lemma a_true_utterance_does_not_by_itself_make_a_source_trustworthy:
  fixes uttersTruth aimsAtHarm trustworthyGuide :: "'s \<Rightarrow> bool"
    and speaker :: "'s"
  assumes "uttersTruth speaker"
    "aimsAtHarm speaker"
    "\<forall> s. aimsAtHarm s \<longrightarrow> \<not> trustworthyGuide s"
  shows "\<not> (\<forall> s. uttersTruth s \<longrightarrow> trustworthyGuide s)"
  using assms by blast

lemma the_same_heavens_do_not_determine_opposite_free_choices:
  assumes "sky first = sky second" "choice first \<noteq> choice second"
  shows "\<not> determined_by sky choice"
  using assms by (rule one_unchanged_observation_cannot_determine_two_opposite_futures)

lemma a_dream_can_help_cause_a_later_action:
  fixes prompts influences :: "'d \<Rightarrow> 'a \<Rightarrow> bool"
    and undertakenBecause :: "'d \<Rightarrow> 'a \<Rightarrow> bool"
    and dream :: "'d"
    and act :: "'a"
  assumes "prompts dream act"
    "\<forall> d a. prompts d a \<longrightarrow> influences d a"
    "\<forall> d a. influences d a \<longrightarrow> undertakenBecause d a"
  shows "undertakenBecause dream act"
  using assms by blast

lemma a_common_cause_can_make_an_animals_behavior_a_sign:
  fixes causedBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and birdMovement comingWeather airCondition :: "'e"
  assumes "causedBy birdMovement airCondition"
    "causedBy comingWeather airCondition"
    "\<not> causedBy comingWeather birdMovement"
  shows "(\<exists> cause. causedBy birdMovement cause \<and> causedBy comingWeather cause) \<and> \<not> causedBy comingWeather birdMovement"
  using assms by blast

lemma allocation_by_lot_need_not_claim_to_predict_the_future:
  fixes equalClaimAllocation lawful predictsFuture :: "'a \<Rightarrow> bool"
    and lottery :: "'a"
  assumes "equalClaimAllocation lottery"
    "\<forall> a. equalClaimAllocation a \<longrightarrow> lawful a"
    "\<not> predictsFuture lottery"
  shows "\<exists> a. lawful a \<and> \<not> predictsFuture a"
  using assms by blast

end
