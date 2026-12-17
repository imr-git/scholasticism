theory Warrant_For_A_Reported_Sign_And_The_Meaning_Of_Words_Disputed
  imports Gifts_Instruction_And_The_Causal_Powers_Of_Things_Disputed
begin

lemma a_natural_sign_preceding_one_kind_of_event_cannot_by_analogy_warrant_every_omen:
  fixes precedesEvent groundedSign :: "'s \<Rightarrow> bool"
    and naturalSign omen :: "'s"
  assumes "precedesEvent naturalSign \<and> groundedSign naturalSign"
    "precedesEvent omen"
    "\<not> groundedSign omen"
  shows "groundedSign naturalSign \<and> \<not> (\<forall> s. precedesEvent s \<longrightarrow> groundedSign s)"
  using assms by blast

lemma a_customary_expectation_is_not_sufficient_authority_for_the_meaning_assigned_to_a_sign:
  fixes customary divinelyGiven dulyInstitutedOmen :: "'s \<Rightarrow> bool"
    and day :: "'s"
  assumes "customary day"
    "\<not> divinelyGiven day"
    "\<forall> s. dulyInstitutedOmen s \<longrightarrow> divinelyGiven s"
  shows "\<not> (\<forall> s. customary s \<longrightarrow> dulyInstitutedOmen s)"
  using assms by (rule a_lucky_day_claim_needs_a_ground_for_its_alleged_signification)

lemma the_pauline_example_of_a_providential_type_does_not_turn_all_earlier_events_into_types:
  fixes underProvidence propheticFigure :: "'e \<Rightarrow> bool"
    and ordinaryEvent :: "'e"
  assumes "underProvidence ordinaryEvent"
    "\<not> propheticFigure ordinaryEvent"
  shows "\<not> (\<forall> e. underProvidence e \<longrightarrow> propheticFigure e)"
  using assms by blast

lemma augustines_example_of_the_damaged_garment_distinguishes_observed_loss_from_future_misfortune:
  fixes presentlyObserved evidenceOfFutureLoss :: "'e \<Rightarrow> bool"
    and garmentDamage :: "'e"
  assumes "presentlyObserved garmentDamage"
    "\<not> evidenceOfFutureLoss garmentDamage"
  shows "\<not> (\<forall> e. presentlyObserved e \<longrightarrow> evidenceOfFutureLoss e)"
  using assms by blast

lemma a_common_cause_can_explain_why_a_present_sign_bears_on_a_later_event:
  fixes producesSign :: "'c \<Rightarrow> 's \<Rightarrow> bool"
    and alsoTendsTo :: "'c \<Rightarrow> 'e \<Rightarrow> bool"
    and sign :: "'s"
    and outcome :: "'e"
    and commonCause :: "'c"
  assumes "producesSign commonCause sign"
    "alsoTendsTo commonCause outcome"
  shows "\<exists> c. producesSign c sign \<and> alsoTendsTo c outcome"
  using assms by blast

lemma a_few_apparent_omens_coming_true_are_insufficient_for_a_universal_rule_of_fortune:
  "finite_forecast_matches 0 \<and> \<not> (\<forall>trial. finite_forecast_matches trial)"
  using several_successful_predictions_do_not_entail_accuracy_in_every_case by blast

lemma a_providential_event_can_be_a_scriptural_type_without_every_providential_event_being_prophetic:
  fixes underProvidence divinelyGivenAsSign :: "'e \<Rightarrow> bool"
    and scripturalFigure ordinaryEvent :: "'e"
  assumes "underProvidence scripturalFigure \<and> divinelyGivenAsSign scripturalFigure"
    "underProvidence ordinaryEvent"
    "\<not> divinelyGivenAsSign ordinaryEvent"
  shows "(\<exists> e. underProvidence e \<and> divinelyGivenAsSign e) \<and> \<not> (\<forall> e. underProvidence e \<longrightarrow> divinelyGivenAsSign e)"
  using assms by blast

lemma the_same_words_spoken_and_written_need_not_support_every_claim_about_the_use_of_the_written_object:
  fixes wording :: "'a \<Rightarrow> 'w"
    and trustsMaterialForm :: "'a \<Rightarrow> bool"
    and spoken written :: "'a"
  assumes "wording spoken = wording written"
    "\<not> trustsMaterialForm spoken"
    "trustsMaterialForm written"
  shows "wording spoken = wording written \<and> spoken \<noteq> written"
  using assms by auto

lemma using_the_asp_as_a_scriptural_simile_does_not_decide_the_efficacy_of_a_human_practice:
  fixes useAsSimile endorsesAttributedPower :: "'s \<Rightarrow> bool"
    and aspImage :: "'s"
  assumes "useAsSimile aspImage"
    "\<not> endorsesAttributedPower aspImage"
  shows "\<not> (\<forall> s. useAsSimile s \<longrightarrow> endorsesAttributedPower s)"
  using assms by blast

lemma the_comparison_with_relics_requires_a_common_ground_for_the_proposed_use:
  fixes honorsSacredObject permittedCarrying :: "'a \<Rightarrow> bool"
    and relic inscription :: "'a"
  assumes "permittedCarrying relic"
    "honorsSacredObject inscription"
    "\<forall> a. honorsSacredObject a \<longrightarrow> permittedCarrying relic \<longrightarrow> permittedCarrying a"
  shows "permittedCarrying inscription"
  using assms by blast

lemma chrysostom_asks_whether_the_gospels_efficacy_is_attributed_to_its_meaning_or_to_the_shapes_of_the_letters:
  fixes carriesWrittenGospel understandsItsMeaning :: "'p \<Rightarrow> bool"
    and bearer :: "'p"
  assumes "carriesWrittenGospel bearer"
    "\<not> understandsItsMeaning bearer"
  shows "\<not> (\<forall> p. carriesWrittenGospel p \<longrightarrow> understandsItsMeaning p)"
  using assms by blast

lemma in_the_reply_the_norm_for_sacred_speech_depends_upon_the_ground_of_confidence:
  fixes containsSacredWords trustsInFastening appropriate :: "'a \<Rightarrow> bool"
    and inscription :: "'a"
  assumes "containsSacredWords inscription"
    "trustsInFastening inscription"
    "\<forall> a. trustsInFastening a \<longrightarrow> \<not> appropriate a"
  shows "\<not> (\<forall> a. containsSacredWords a \<longrightarrow> appropriate a)"
  using assms by (rule sacred_words_do_not_license_every_use_of_an_inscription)

lemma the_unjust_judge_in_a_parable_demonstrates_that_scriptural_comparison_is_not_commendation:
  fixes usedInScripturalComparison conductCommended :: "'s \<Rightarrow> bool"
    and unjustJudge :: "'s"
  assumes "usedInScripturalComparison unjustJudge"
    "\<not> conductCommended unjustJudge"
  shows "\<not> (\<forall> s. usedInScripturalComparison s \<longrightarrow> conductCommended s)"
  using assms by blast

lemma a_containers_shape_can_vary_while_the_relic_and_its_referent_stay_the_same:
  fixes relicIn :: "'v \<Rightarrow> 'r"
    and triangular :: "'v \<Rightarrow> bool"
    and first second :: "'v"
  assumes "relicIn first = relicIn second"
    "triangular first"
    "\<not> triangular second"
  shows "relicIn first = relicIn second \<and> first \<noteq> second"
  using assms by auto

lemma the_reply_to_chrysostom_restricts_the_censure_to_prioritizing_graphic_form_over_understanding:
  fixes usesWrittenGospel givesPriorityToMarks censuredByThisPassage :: "'a \<Rightarrow> bool"
    and reading :: "'a"
  assumes "usesWrittenGospel reading"
    "\<not> givesPriorityToMarks reading"
    "\<forall> a. censuredByThisPassage a \<longrightarrow> givesPriorityToMarks a"
  shows "usesWrittenGospel reading \<and> \<not> censuredByThisPassage reading"
  using assms by blast

end
