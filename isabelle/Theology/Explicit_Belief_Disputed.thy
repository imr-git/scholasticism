theory Explicit_Belief_Disputed
  imports Assent_And_Inquiry_Disputed
begin

lemma the_absence_of_a_preacher_can_block_the_route_from_hearing_to_explicit_belief:
  fixes hears canExplicitlyBelieve obliged :: "'p \<Rightarrow> bool"
    and hearer :: "'p"
  assumes "\<not> hears hearer"
    "\<forall> p. canExplicitlyBelieve p \<longrightarrow> hears p"
    "\<forall> p. obliged p \<longrightarrow> canExplicitlyBelieve p"
  shows "\<not> obliged hearer"
  using assms by blast

lemma the_cheek_precept_supplies_the_objections_model_of_inward_preparedness:
  fixes readyForCharitableResponse externallyTurnsCheek meetsCharitablePrecept :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "readyForCharitableResponse person"
    "\<not> externallyTurnsCheek person"
    "\<forall> p. readyForCharitableResponse p \<longrightarrow> meetsCharitablePrecept p"
  shows "\<exists> p. meetsCharitablePrecept p \<and> \<not> externallyTurnsCheek p"
  using assms by blast

lemma a_readiness_only_account_of_obedience_would_make_readiness_sufficient_for_faith_by_analogy:
  fixes ready obeys fulfillsFaith :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "ready person"
    "\<forall> p. ready p \<longrightarrow> obeys p"
    "\<forall> p. obeys p \<longrightarrow> fulfillsFaith p"
  shows "fulfillsFaith person"
  using assms by blast

lemma hebrews_names_two_determinate_contents_of_belief_for_one_who_approaches_god:
  fixes approaches believesExistence believesReward :: "'p \<Rightarrow> bool"
    and seeker :: "'p"
  assumes "approaches seeker"
    "\<forall> p. approaches p \<longrightarrow> believesExistence p"
    "\<forall> p. approaches p \<longrightarrow> believesReward p"
  shows "believesExistence seeker \<and> believesReward seeker"
  using assms by blast

lemma power_with_the_help_of_grace_differs_from_unaided_power:
  fixes obliged canWithGrace canUnaided :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "obliged person"
    "canWithGrace person"
    "\<not> canUnaided person"
  shows "(\<exists> p. obliged p \<and> canWithGrace p) \<and> \<not> (\<forall> p. obliged p \<longrightarrow> canUnaided p)"
  using assms by blast

lemma readiness_for_a_consequent_deed_can_coexist_with_a_determinate_principal_object:
  fixes principalObject requiresDeterminateLove :: "'o \<Rightarrow> bool"
    and god neighbor :: "'o"
  assumes "principalObject god \<and> principalObject neighbor"
    "\<forall> x. principalObject x \<longrightarrow> requiresDeterminateLove x"
  shows "requiresDeterminateLove god \<and> requiresDeterminateLove neighbor"
  using assms by blast

lemma submission_to_a_commander_is_distinct_from_the_contents_of_all_possible_commands:
  fixes submitted obedient :: "'p \<Rightarrow> bool"
    and hasEncountered :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and person :: "'p"
    and command :: "'c"
  assumes "submitted person"
    "\<forall> p. submitted p \<longrightarrow> obedient p"
    "\<not> hasEncountered person command"
  shows "\<exists> p. obedient p \<and> \<not> hasEncountered p command"
  using assms by blast

lemma uniform_necessity_of_all_explicit_contents_would_impose_uniform_obligations:
  fixes necessary obligatory :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and first second :: "'p"
    and claim :: "'c"
  assumes "\<forall> p. necessary p claim"
    "\<forall> p c. necessary p c \<longrightarrow> obligatory p c"
  shows "obligatory first claim \<and> obligatory second claim"
  using assms by blast

lemma the_rule_against_testing_unrequired_contents_would_make_examination_evidence_of_obligation:
  fixes examined explicitlyObliged :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and learner :: "'p"
    and detail :: "'c"
  assumes "examined learner detail"
    "\<forall> p c. examined p c \<longrightarrow> explicitlyObliged p c"
  shows "\<exists> c. examined learner c \<and> explicitlyObliged learner c"
  using assms by blast

lemma indiscriminate_reliance_on_a_fallible_teacher_carries_the_teachers_error_to_the_learner:
  fixes accepts :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and falseOf :: "'c \<Rightarrow> bool"
    and teacher learner :: "'p"
    and errorClaim :: "'c"
  assumes "accepts teacher errorClaim \<and> falseOf errorClaim"
    "\<forall> c. accepts teacher c \<longrightarrow> accepts learner c"
  shows "\<exists> c. accepts learner c \<and> falseOf c"
  using assms by blast

lemma gregorys_reading_of_the_oxen_and_asses_models_an_asymmetry_of_instruction:
  fixes instructs reliesOn :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and teacher learner :: "'p"
  assumes "instructs teacher learner"
    "\<forall> p q. instructs p q \<longrightarrow> reliesOn q p"
  shows "\<exists> p q. instructs p q \<and> reliesOn q p"
  using assms by blast

lemma a_teachers_obligation_can_strictly_exceed_the_common_requirement:
  fixes explicitlyOwed :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and teacher learner :: "'p"
    and detail :: "'c"
  assumes "explicitlyOwed teacher detail"
    "\<not> explicitlyOwed learner detail"
  shows "\<not> (\<forall> p q c. explicitlyOwed p c \<longrightarrow> explicitlyOwed q c)"
  using assms by blast

lemma an_examination_for_suspected_error_does_not_make_every_failure_culpable:
  fixes testedOnSubtlety obstinate culpableOnThisGround :: "'p \<Rightarrow> bool"
    and learner :: "'p"
  assumes "testedOnSubtlety learner"
    "\<not> obstinate learner"
    "\<forall> p. culpableOnThisGround p \<longrightarrow> obstinate p"
  shows "\<exists> p. testedOnSubtlety p \<and> \<not> culpableOnThisGround p"
  using assms by blast

lemma qualified_reliance_on_a_teacher_excludes_a_claim_departing_from_the_divine_rule:
  fixes teacherAffirms agreesWithDivineTeaching owedByReliance :: "'c \<Rightarrow> bool"
    and errorClaim :: "'c"
  assumes "teacherAffirms errorClaim"
    "\<not> agreesWithDivineTeaching errorClaim"
    "\<forall> c. owedByReliance c \<longrightarrow> agreesWithDivineTeaching c"
  shows "\<exists> c. teacherAffirms c \<and> \<not> owedByReliance c"
  using assms by blast

lemma ignorance_in_the_mediators_would_limit_what_humans_could_be_required_to_know:
  fixes knownToAngels requiredExplicitly :: "'c \<Rightarrow> bool"
    and mystery :: "'c"
  assumes "\<not> knownToAngels mystery"
    "\<forall> c. requiredExplicitly c \<longrightarrow> knownToAngels c"
  shows "\<not> requiredExplicitly mystery"
  using assms by blast

lemma reading_the_baptists_question_as_ignorance_supplies_a_proposed_exception_among_the_great:
  fixes eminent explicitlyKnows :: "'p \<Rightarrow> bool"
    and john :: "'p"
  assumes "eminent john"
    "\<not> explicitlyKnows john"
  shows "\<not> (\<forall> p. eminent p \<longrightarrow> explicitlyKnows p)"
  using assms by blast

lemma a_saved_gentile_without_any_faith_in_christ_would_defeat_its_universal_necessity:
  fixes saved explicitFaith implicitFaith :: "'p \<Rightarrow> bool"
    and gentile :: "'p"
  assumes "saved gentile"
    "\<not> explicitFaith gentile \<and> \<not> implicitFaith gentile"
  shows "\<not> (\<forall> p. saved p \<longrightarrow> explicitFaith p \<or> implicitFaith p)"
  using assms by blast

lemma augustines_mediation_principle_applies_across_differences_of_age:
  fixes delivered throughChrist :: "'p \<Rightarrow> bool"
    and infant adult :: "'p"
  assumes "delivered infant \<and> delivered adult"
    "\<forall> p. delivered p \<longrightarrow> throughChrist p"
  shows "throughChrist infant \<and> throughChrist adult"
  using assms by blast

lemma learning_details_about_a_mystery_need_not_begin_from_total_ignorance:
  fixes previouslyKnown laterKnown :: "'c \<Rightarrow> bool"
    and mystery furtherReason :: "'c"
  assumes "previouslyKnown mystery"
    "laterKnown furtherReason \<and> \<not> previouslyKnown furtherReason"
  shows "(\<exists> c. previouslyKnown c) \<and> (\<exists> c. laterKnown c \<and> \<not> previouslyKnown c)"
  using assms by blast

lemma asking_about_a_future_event_does_not_retract_testimony_about_a_past_event:
  fixes previouslyAttested asksAbout :: "'c \<Rightarrow> bool"
    and incarnation futureEvent :: "'c"
  assumes "previouslyAttested incarnation"
    "asksAbout futureEvent"
    "incarnation \<noteq> futureEvent"
  shows "\<exists> p q. previouslyAttested p \<and> asksAbout q \<and> p \<noteq> q"
  using assms by blast

lemma belief_in_divine_deliverance_can_include_implicit_faith_without_explicit_identification:
  fixes trustsProvidentialDeliverance implicitFaith explicitlyNamesChrist :: "'p \<Rightarrow> bool"
    and gentile :: "'p"
  assumes "trustsProvidentialDeliverance gentile"
    "\<forall> p. trustsProvidentialDeliverance p \<longrightarrow> implicitFaith p"
    "\<not> explicitlyNamesChrist gentile"
  shows "\<exists> p. implicitFaith p \<and> \<not> explicitlyNamesChrist p"
  using assms by blast

end
