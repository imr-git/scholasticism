theory What_Evidence_For_A_Future_Event_Can_Show_Disputed
  imports The_Object_Of_Honor_And_The_Causes_Of_Misattribution_Disputed Signs_And_Foreknowledge
begin

lemma the_name_divination_does_not_by_itself_establish_a_proper_share_in_divine_knowledge:
  fixes namedFromDivine properlyParticipates sacred :: "'a \<Rightarrow> bool"
    and forecast :: "'a"
  assumes "namedFromDivine forecast"
    "\<forall> a. namedFromDivine a \<longrightarrow> properlyParticipates a"
    "\<forall> a. properlyParticipates a \<longrightarrow> sacred a"
  shows "sacred forecast"
  using assms by blast

lemma augustines_praise_of_understanding_covers_a_proposed_art_only_if_it_yields_genuine_understanding:
  fixes calledArt suppliesKnowledge worthyAsKnowledge :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "calledArt practice"
    "\<forall> a. calledArt a \<longrightarrow> suppliesKnowledge a"
    "\<forall> a. suppliesKnowledge a \<longrightarrow> worthyAsKnowledge a"
  shows "worthyAsKnowledge practice"
  using assms by blast

lemma a_natural_desire_for_knowledge_does_not_settle_the_suitability_of_every_way_of_seeking_it:
  fixes seeksNaturalEnd adequatelyGrounded :: "'a \<Rightarrow> bool"
    and unsupported :: "'a"
  assumes "seeksNaturalEnd unsupported"
    "\<not> adequatelyGrounded unsupported"
  shows "\<not> (\<forall> a. seeksNaturalEnd a \<longrightarrow> adequatelyGrounded a)"
  using assms by blast

definition has_completed_quinquennium :: "nat \<Rightarrow> bool" where
  "has_completed_quinquennium elapsedYears = (5 \<le> elapsedYears)"

lemma the_historical_disciplinary_period_for_divination_is_five_years_in_the_contrary_authority:
  "\<not> has_completed_quinquennium 4 \<and> has_completed_quinquennium 5"
  by (simp add: has_completed_quinquennium_def)

lemma reception_of_a_divine_gift_and_a_claim_to_self_acquired_divine_knowledge_are_different_relations:
  fixes receivedFromGod presumptuouslyAppropriated :: "'a \<Rightarrow> bool"
    and revelation :: "'a"
  assumes "receivedFromGod revelation"
    "\<not> presumptuouslyAppropriated revelation"
  shows "\<not> (\<forall> a. receivedFromGod a \<longleftrightarrow> presumptuouslyAppropriated a)"
  using assms by blast

lemma a_rule_founded_on_one_observation_cannot_certainly_predict_two_compatible_opposite_outcomes:
  fixes observation :: "'w \<Rightarrow> 's"
    and outcome :: "'w \<Rightarrow> bool"
    and first second :: "'w"
  assumes "observation first = observation second"
    "outcome first \<noteq> outcome second"
  shows "\<not> determined_by observation outcome"
  using assms by (rule one_unchanged_observation_cannot_determine_two_opposite_futures)

lemma the_human_desire_to_know_can_be_satisfied_by_a_mode_of_inquiry_proportionate_to_its_object:
  fixes seeksKnowledge proportionateMode :: "'a \<Rightarrow> bool"
    and causalForecast unsupportedForecast :: "'a"
  assumes "seeksKnowledge causalForecast"
    "proportionateMode causalForecast"
    "seeksKnowledge unsupportedForecast"
    "\<not> proportionateMode unsupportedForecast"
  shows "(\<exists> a. seeksKnowledge a \<and> proportionateMode a) \<and> (\<exists> a. seeksKnowledge a \<and> \<not> proportionateMode a)"
  using assms by blast

lemma classifying_an_inquiry_by_its_end_does_not_exhaust_the_classification_of_its_manner:
  fixes curiosityByEnd superstitionByMode :: "'a \<Rightarrow> bool"
    and inquiry :: "'a"
  assumes "curiosityByEnd inquiry"
    "superstitionByMode inquiry"
  shows "\<not> (\<forall> a. curiosityByEnd a \<longrightarrow> \<not> superstitionByMode a)"
  using assms by blast

lemma an_argument_denying_improper_cult_must_cover_both_giving_a_sign_of_honor_and_improperly_claiming_guidance:
  fixes improperWorship makesOffering :: "'a \<Rightarrow> bool"
    and appeal :: "'a"
  assumes "\<forall> a. improperWorship a \<longrightarrow> makesOffering a"
    "\<not> makesOffering appeal"
  shows "\<not> improperWorship appeal"
  using assms by blast

lemma the_absence_of_one_corresponding_institution_is_insufficient_without_a_rule_about_all_opposing_practices:
  fixes contraryAbuse hasMatchingInstitution :: "'a \<Rightarrow> bool"
    and inquiry :: "'a"
  assumes "\<not> hasMatchingInstitution inquiry"
    "\<forall> a. contraryAbuse a \<longrightarrow> hasMatchingInstitution a"
  shows "\<not> contraryAbuse inquiry"
  using assms by blast

lemma the_contrary_joins_origens_attribution_of_agency_to_augustines_rule_about_fellowship:
  fixes withinOrigensAccount involvesFellowship superstitious :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "withinOrigensAccount practice"
    "\<forall> a. withinOrigensAccount a \<longrightarrow> involvesFellowship a"
    "\<forall> a. involvesFellowship a \<longrightarrow> superstitious a"
  shows "superstitious practice"
  using assms by blast

lemma one_and_the_same_inquiry_can_be_described_by_its_intended_end_and_its_chosen_mode:
  fixes seeksUndueKnowledge usesIllicitMode curious superstitious :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "seeksUndueKnowledge practice"
    "usesIllicitMode practice"
    "\<forall> a. seeksUndueKnowledge a \<longrightarrow> curious a"
    "\<forall> a. usesIllicitMode a \<longrightarrow> superstitious a"
  shows "curious practice \<and> superstitious practice"
  using assms by blast

lemma aquinas_places_the_alleged_agreement_under_improper_worship_whether_tacit_or_express:
  fixes tacit express implicitOrExpress groundOfClassification :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. tacit a \<longrightarrow> implicitOrExpress a"
    "\<forall> a. express a \<longrightarrow> implicitOrExpress a"
    "\<forall> a. implicitOrExpress a \<longrightarrow> groundOfClassification a"
  shows "\<forall> a. tacit a \<or> express a \<longrightarrow> groundOfClassification a"
  using assms by blast

lemma an_institution_cited_for_one_period_need_not_be_present_in_another:
  fixes includesAuthorizedTemporalInquiry :: "'e \<Rightarrow> bool"
    and oldLaw newLaw :: "'e"
  assumes "includesAuthorizedTemporalInquiry oldLaw"
    "\<not> includesAuthorizedTemporalInquiry newLaw"
  shows "oldLaw \<noteq> newLaw \<and> \<not> (\<forall> e. \<not> includesAuthorizedTemporalInquiry e)"
  using assms by auto

lemma a_common_general_fault_need_not_determine_the_only_special_kind_of_an_inquiry:
  fixes broadClass kind :: "'a \<Rightarrow> 'k"
    and first second :: "'a"
  assumes "broadClass first = broadClass second"
    "kind first \<noteq> kind second"
  shows "\<not> (\<forall> a b. broadClass a = broadClass b \<longrightarrow> kind a = kind b)"
  using assms by blast

lemma identity_of_a_remote_end_does_not_require_identity_of_the_immediate_object:
  fixes aim :: "'a \<Rightarrow> 'g"
    and objectOf :: "'a \<Rightarrow> 'o"
    and first second :: "'a"
  assumes "aim first = aim second"
    "objectOf first \<noteq> objectOf second"
  shows "aim first = aim second \<and> first \<noteq> second"
  using assms by auto

lemma the_comparison_with_detraction_treats_means_of_expression_as_if_they_were_means_of_discovery:
  fixes content :: "'a \<Rightarrow> 'c"
    and differentChannel :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and speech writing :: "'a"
  assumes "content speech = content writing"
    "differentChannel speech writing"
  shows "\<exists> a b. differentChannel a b \<and> content a = content b"
  using assms by blast

lemma isidores_enumeration_contains_more_than_one_kind_of_foretelling:
  fixes listedByIsidore :: "'k \<Rightarrow> bool"
    and first second :: "'k"
  assumes "listedByIsidore first"
    "listedByIsidore second"
    "first \<noteq> second"
  shows "\<exists> a b. listedByIsidore a \<and> listedByIsidore b \<and> a \<noteq> b"
  using assms by blast

lemma the_more_specific_feature_of_explicit_invocation_can_be_absent_from_another_case_under_the_same_genus:
  fixes generalFault explicitRequest :: "'a \<Rightarrow> bool"
    and one two :: "'a"
  assumes "generalFault one"
    "generalFault two"
    "explicitRequest one"
    "\<not> explicitRequest two"
  shows "generalFault one \<and> generalFault two \<and> one \<noteq> two"
  using assms by auto

lemma the_production_of_the_sign_distinguishes_a_lot_from_an_observation_even_when_both_seek_hidden_knowledge:
  fixes explicitlyInvokes producedForConsultation :: "'a \<Rightarrow> bool"
    and omen lot :: "'a"
  assumes "\<not> producedForConsultation omen"
    "producedForConsultation lot"
    "\<not> explicitlyInvokes omen \<and> \<not> explicitlyInvokes lot"
  shows "omen \<noteq> lot \<and> \<not> explicitlyInvokes omen \<and> \<not> explicitlyInvokes lot"
  using assms by (rule an_omen_and_a_lot_are_distinguished_by_the_production_of_the_sign)

lemma signs_that_express_prior_knowledge_and_signs_used_to_acquire_knowledge_have_different_inferential_roles:
  fixes epistemicBasis :: "'a \<Rightarrow> 's"
    and displaysSameContent :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "displaysSameContent first second"
    "epistemicBasis first \<noteq> epistemicBasis second"
  shows "displaysSameContent first second \<and> first \<noteq> second"
  using assms by auto

end
