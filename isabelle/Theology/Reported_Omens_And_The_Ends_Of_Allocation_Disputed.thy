theory Reported_Omens_And_The_Ends_Of_Allocation_Disputed
  imports Questions_Coincidences_And_Limits_Of_Inference_Disputed
begin

lemma a_report_about_josephs_divining_cup_is_evidence_of_speech_before_it_is_evidence_of_a_practice:
  fixes mentionsDivining literallyProfessesPractice establishesPractice :: "'a \<Rightarrow> bool"
    and cupSpeech :: "'a"
  assumes "mentionsDivining cupSpeech"
    "\<forall> a. mentionsDivining a \<longrightarrow> literallyProfessesPractice a"
    "\<forall> a. literallyProfessesPractice a \<longrightarrow> establishesPractice a"
  shows "establishesPractice cupSpeech"
  using assms by blast

lemma the_seasonal_behavior_named_in_jeremiah_has_a_limited_object_even_on_the_objectors_reading:
  fixes indicatedBySeasonalBehavior :: "'e \<Rightarrow> bool"
    and season unrelatedEvent :: "'e"
  assumes "indicatedBySeasonalBehavior season"
    "\<not> indicatedBySeasonalBehavior unrelatedEvent"
  shows "(\<exists> e. indicatedBySeasonalBehavior e) \<and> \<not> (\<forall> e. indicatedBySeasonalBehavior e)"
  using assms by blast

lemma gideons_attention_to_a_reported_dream_supplies_a_particular_example_in_the_objection:
  fixes attendedToSign readAsProvidential :: "'a \<Rightarrow> bool"
    and gideon :: "'a"
  assumes "attendedToSign gideon"
    "readAsProvidential gideon"
  shows "\<exists> a. attendedToSign a \<and> readAsProvidential a"
  using assms by blast

lemma deuteronomys_prohibition_is_directed_to_the_observance_of_auguries:
  fixes prohibitedAugury allowed :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "prohibitedAugury practice"
    "\<forall> a. prohibitedAugury a \<longrightarrow> \<not> allowed a"
  shows "\<not> allowed practice"
  using assms by blast

lemma augustines_reading_of_joseph_distinguishes_reference_to_a_public_belief_from_serious_avowal:
  fixes mentionsPopularView seriouslyAvows :: "'s \<Rightarrow> bool"
    and speech :: "'s"
  assumes "mentionsPopularView speech"
    "\<not> seriouslyAvows speech"
  shows "\<not> (\<forall> s. mentionsPopularView s \<longrightarrow> seriouslyAvows s)"
  using assms by blast

lemma limited_use_of_bird_behavior_as_a_natural_sign_does_not_make_it_a_warrant_for_every_future_event:
  fixes naturallyConnected fallsWithinInference :: "'e \<Rightarrow> bool"
    and seasonalPhase otherEvent :: "'e"
  assumes "naturallyConnected seasonalPhase"
    "\<forall> e. naturallyConnected e \<longrightarrow> fallsWithinInference e"
    "\<not> fallsWithinInference otherEvent"
  shows "fallsWithinInference seasonalPhase \<and> \<not> (\<forall> e. fallsWithinInference e)"
  using assms by blast

lemma the_reply_reads_gideon_and_eliezer_by_particular_providence_and_prior_prayer:
  fixes providentiallyDirected followsPrayer acceptedInReading :: "'a \<Rightarrow> bool"
    and gideon eliezer :: "'a"
  assumes "providentiallyDirected gideon"
    "followsPrayer eliezer"
    "\<forall> a. providentiallyDirected a \<longrightarrow> acceptedInReading a"
    "\<forall> a. followsPrayer a \<longrightarrow> acceptedInReading a"
  shows "acceptedInReading gideon \<and> acceptedInReading eliezer"
  using assms by blast

lemma augustines_gloss_supports_a_use_of_a_lot_in_human_doubt_under_the_glosss_stated_interpretation:
  fixes underHumanDoubt treatedAsPermitted :: "'l \<Rightarrow> bool"
    and citedLot :: "'l"
  assumes "underHumanDoubt citedLot"
    "treatedAsPermitted citedLot"
  shows "\<exists> l. underHumanDoubt l \<and> treatedAsPermitted l"
  using assms by blast

lemma scriptural_uses_of_lots_witness_more_than_one_possible_end_of_the_practice:
  fixes endOf :: "'l \<Rightarrow> 'e"
    and matthias jonah :: "'l"
    and appointment identification :: "'e"
  assumes "endOf matthias = appointment"
    "endOf jonah = identification"
    "appointment \<noteq> identification"
  shows "endOf matthias \<noteq> endOf jonah"
  using assms by metis

lemma a_narrative_of_a_contest_does_not_establish_that_a_contest_is_authorized_to_decide_hidden_guilt:
  fixes reportedContest judicialTestForGuilt :: "'a \<Rightarrow> bool"
    and davidsEncounter :: "'a"
  assumes "reportedContest davidsEncounter"
    "\<not> judicialTestForGuilt davidsEncounter"
  shows "\<not> (\<forall> a. reportedContest a \<longrightarrow> judicialTestForGuilt a)"
  using assms by blast

lemma a_disciplinary_rule_against_using_lots_for_every_decision_has_a_determinate_scope:
  fixes indiscriminateDecision allocatedBetweenEquals :: "'l \<Rightarrow> bool"
    and tiedAllocation :: "'l"
  assumes "allocatedBetweenEquals tiedAllocation"
    "\<not> indiscriminateDecision tiedAllocation"
  shows "\<not> (\<forall> l. allocatedBetweenEquals l \<longrightarrow> indiscriminateDecision l)"
  using assms by blast

lemma an_ordeal_cannot_supply_authorized_judgment_about_hidden_guilt_in_the_absence_of_evidence:
  fixes voluntaryConfession establishedTestimony judgeableOnTheseGrounds :: "'c \<Rightarrow> bool"
    and concealedCase :: "'c"
  assumes "\<not> voluntaryConfession concealedCase"
    "\<not> establishedTestimony concealedCase"
    "\<forall> c. judgeableOnTheseGrounds c \<longrightarrow> voluntaryConfession c \<or> establishedTestimony c"
  shows "\<not> judgeableOnTheseGrounds concealedCase"
  using assms by blast

end
