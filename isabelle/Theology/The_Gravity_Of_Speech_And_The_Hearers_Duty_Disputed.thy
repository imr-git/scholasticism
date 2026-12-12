theory The_Gravity_Of_Speech_And_The_Hearers_Duty_Disputed
  imports The_Subject_Of_A_Report_And_The_Good_Of_Reputation_Disputed
begin

lemma a_comparison_involving_the_divinity_of_christ_does_not_immediately_rank_every_injury_to_a_good_name:
  fixes speciallyOffendsFaith graveInThatRespect :: "'a \<Rightarrow> bool"
    and speechAgainstChrist :: "'a"
  assumes "speciallyOffendsFaith speechAgainstChrist"
    "\<forall> a. speciallyOffendsFaith a \<longrightarrow> graveInThatRespect a"
  shows "graveInThatRespect speechAgainstChrist"
  using assms by blast

lemma the_objections_transitive_comparison_requires_both_intermediate_rankings_to_use_the_same_scale:
  fixes gravityDetraction gravityInsult gravityAdultery :: "nat"
  assumes "gravityInsult < gravityDetraction"
    "gravityAdultery < gravityInsult"
  shows "gravityAdultery < gravityDetraction"
  using assms by arith

lemma the_objection_from_envy_requires_an_order_preserving_relation_between_the_source_vice_and_the_resulting_act:
  fixes origin :: "'a \<Rightarrow> 'v"
    and actGravity :: "'a \<Rightarrow> nat"
    and viceGravity :: "'v \<Rightarrow> nat"
    and detraction insult :: "'a"
  assumes "viceGravity (origin insult) < viceGravity (origin detraction)"
    "\<forall> x y. viceGravity (origin x) < viceGravity (origin y) \<longrightarrow> actGravity x < actGravity y"
  shows "actGravity insult < actGravity detraction"
  using assms by blast

lemma gregorys_dust_image_concerns_the_speakers_loss_of_access_to_truth:
  fixes slanders obscuresOwnSight harmsSpeaker :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "slanders act"
    "\<forall> a. slanders a \<longrightarrow> obscuresOwnSight a"
    "\<forall> a. obscuresOwnSight a \<longrightarrow> harmsSpeaker a"
  shows "harmsSpeaker act"
  using assms by blast

lemma the_contrarys_comparison_of_words_with_deeds_is_conditional_on_its_stated_ranking_premise:
  fixes word deed :: "'a \<Rightarrow> bool"
    and gravity :: "'a \<Rightarrow> nat"
    and detraction other :: "'a"
  assumes "word detraction"
    "deed other"
    "\<forall> a b. word a \<longrightarrow> deed b \<longrightarrow> gravity a < gravity b"
  shows "gravity detraction < gravity other"
  using assms by blast

lemma speech_against_christs_divinity_introduces_the_additional_object_of_blasphemy:
  fixes deniesDivinity blasphemy simpleDetractionOnly :: "'a \<Rightarrow> bool"
    and speech :: "'a"
  assumes "deniesDivinity speech"
    "\<forall> a. deniesDivinity a \<longrightarrow> blasphemy a"
    "\<forall> a. blasphemy a \<longrightarrow> \<not> simpleDetractionOnly a"
  shows "\<not> simpleDetractionOnly speech"
  using assms by blast

lemma giving_an_occasion_for_enmity_does_not_compel_the_hearer_to_enmity:
  fixes givesOccasion hearerHates :: "'a \<Rightarrow> bool"
    and rejectedSuggestion :: "'a"
  assumes "givesOccasion rejectedSuggestion"
    "\<not> hearerHates rejectedSuggestion"
  shows "\<not> (\<forall> a. givesOccasion a \<longrightarrow> hearerHates a)"
  using assms by blast

lemma the_gravity_of_two_source_vices_can_rank_them_oppositely_to_the_gravity_of_two_resulting_acts:
  "\<exists>(sourceGravity :: bool \<Rightarrow> nat) (actGravity :: bool \<Rightarrow> nat).
      sourceGravity False < sourceGravity True \<and> actGravity True < actGravity False"
  by (rule exI[of _ "\<lambda>a. if a then 2 else 1"], rule exI[of _ "\<lambda>a. if a then 1 else 2"], simp)

lemma a_spiritual_blindness_shared_with_other_faults_cannot_uniquely_classify_detraction:
  fixes detraction obscuresTruth :: "'a \<Rightarrow> bool"
    and otherFault :: "'a"
  assumes "\<not> detraction otherFault"
    "obscuresTruth otherFault"
  shows "\<not> (\<forall> a. obscuresTruth a \<longrightarrow> detraction a)"
  using assms by blast

lemma the_objection_from_gregory_transfers_discretion_over_ones_own_reputation_to_someone_elses:
  fixes mayAcceptLossFor :: "'p \<Rightarrow> bool"
    and self neighbor :: "'p"
  assumes "mayAcceptLossFor self"
    "mayAcceptLossFor self \<longrightarrow> mayAcceptLossFor neighbor"
  shows "mayAcceptLossFor neighbor"
  using assms by blast

lemma sirachs_duty_not_to_contradict_truth_does_not_require_approval_of_every_true_but_injurious_report:
  fixes trueContent unjustUtterance :: "'a \<Rightarrow> bool"
    and report :: "'a"
  assumes "trueContent report"
    "unjustUtterance report"
  shows "\<not> (\<forall> a. trueContent a \<longrightarrow> \<not> unjustUtterance a)"
  using assms by blast

lemma the_objection_from_humility_as_a_result_requires_the_result_to_justify_the_speakers_act:
  fixes occasionsHumility permissible :: "'a \<Rightarrow> bool"
    and report :: "'a"
  assumes "occasionsHumility report"
    "\<forall> a. occasionsHumility a \<longrightarrow> permissible a"
  shows "permissible report"
  using assms by blast

lemma jeromes_warning_to_listeners_covers_a_hearer_who_encourages_the_wrong:
  fixes encourages cooperates :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and unjustSpeech :: "'a \<Rightarrow> bool"
    and hearer :: "'p"
    and speech :: "'a"
  assumes "encourages hearer speech"
    "unjustSpeech speech"
    "\<forall> p a. encourages p a \<longrightarrow> unjustSpeech a \<longrightarrow> cooperates p a"
  shows "cooperates hearer speech"
  using assms by (rule encouraging_detraction_can_make_the_hearer_a_participant)

lemma one_persons_discretion_to_bear_a_loss_does_not_confer_discretion_over_a_neighbors_good_name:
  fixes canWaive :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and self neighbor :: "'p"
  assumes "canWaive self self"
    "\<not> canWaive self neighbor"
  shows "\<not> (\<forall> p q. canWaive p p \<longrightarrow> canWaive p q)"
  using assms by blast

lemma a_listener_can_object_to_an_injurious_utterance_while_accepting_the_truth_of_its_content:
  fixes acceptsContent objectsToInjury :: "'r \<Rightarrow> bool"
    and report :: "'r"
  assumes "acceptsContent report"
    "objectsToInjury report"
  shows "\<not> (\<forall> r. objectsToInjury r \<longrightarrow> \<not> acceptsContent r)"
  using assms by blast

lemma a_good_that_providence_draws_from_an_injury_does_not_become_the_injurers_intended_end:
  fixes produces intends :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and injury :: "'a"
    and spiritualGood :: "'g"
  assumes "produces injury spiritualGood"
    "\<not> intends injury spiritualGood"
  shows "\<not> (\<forall> a g. produces a g \<longrightarrow> intends a g)"
  using assms by blast

end
