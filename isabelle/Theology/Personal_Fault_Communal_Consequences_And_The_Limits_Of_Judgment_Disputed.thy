theory Personal_Fault_Communal_Consequences_And_The_Limits_Of_Judgment_Disputed
  imports The_Purpose_Of_Redress_And_The_Limits_Of_Authority_Disputed Force_Consent_And_Fear
begin

lemma the_wheat_and_weeds_objection_treats_matthews_limit_as_extending_to_every_case:
  fixes fallsUnderParable excluded :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. fallsUnderParable c"
    "\<forall> c. fallsUnderParable c \<longrightarrow> excluded c"
  shows "\<forall> c. excluded c"
  using assms by blast

lemma giving_all_grave_faults_one_temporal_judgment_requires_an_extra_premise_about_their_relevant_differences:
  fixes grave :: "'a \<Rightarrow> bool"
    and temporalAssessment :: "'a \<Rightarrow> 'g"
    and first second :: "'a"
  assumes "grave first"
    "grave second"
    "\<forall> a b. grave a \<longrightarrow> grave b \<longrightarrow> temporalAssessment a = temporalAssessment b"
  shows "temporalAssessment first = temporalAssessment second"
  using assms by blast

lemma the_publicity_of_a_wrong_proves_a_harmful_example_only_on_a_separate_premise_about_the_observers_response:
  fixes publicKnowledge promptsImitation :: "'a \<Rightarrow> bool"
    and caseKnown :: "'a"
  assumes "publicKnowledge caseKnown"
    "\<forall> a. publicKnowledge a \<longrightarrow> promptsImitation a"
  shows "promptsImitation caseKnown"
  using assms by blast

lemma the_contrary_invokes_the_presence_of_temporal_judgments_in_the_older_legislative_texts:
  fixes scripturalLegislation specifiesTemporalConsequence :: "'t \<Rightarrow> bool"
    and provision :: "'t"
  assumes "scripturalLegislation provision"
    "specifiesTemporalConsequence provision"
  shows "\<exists> t. scripturalLegislation t \<and> specifiesTemporalConsequence t"
  using assms by blast

lemma a_condition_of_risk_to_the_wheat_distinguishes_the_parables_scope_from_an_unconditional_statement:
  fixes endangersInnocent constrainedByParable :: "'c \<Rightarrow> bool"
    and mixedCase :: "'c"
  assumes "endangersInnocent mixedCase"
    "\<forall> c. endangersInnocent c \<longrightarrow> constrainedByParable c"
  shows "\<exists> c. endangersInnocent c \<and> constrainedByParable c"
  using assms by blast

lemma a_common_theological_classification_of_fault_does_not_make_every_present_social_consequence_equal:
  fixes grave :: "'a \<Rightarrow> bool"
    and socialConsequence :: "'a \<Rightarrow> 'g"
    and first second :: "'a"
  assumes "grave first \<and> grave second"
    "socialConsequence first \<noteq> socialConsequence second"
  shows "\<not> (\<forall> a b. grave a \<longrightarrow> grave b \<longrightarrow> socialConsequence a = socialConsequence b)"
  using assms by blast

lemma the_claim_about_public_example_depends_on_which_of_two_psychological_effects_dominates:
  fixes publicCase promptsImitation contrastingEffect :: "'c \<Rightarrow> bool"
    and instanceCase :: "'c"
  assumes "publicCase instanceCase"
    "contrastingEffect instanceCase"
    "\<forall> c. contrastingEffect c \<longrightarrow> \<not> promptsImitation c"
  shows "publicCase instanceCase \<and> \<not> promptsImitation instanceCase"
  using assms by blast

lemma one_persons_will_does_not_follow_from_anothers_wrongdoing:
  fixes sharesConsequence consented :: "'p \<Rightarrow> bool"
    and member :: "'p"
  assumes "sharesConsequence member"
    "\<not> consented member"
  shows "\<not> (\<forall> p. sharesConsequence p \<longrightarrow> consented p)"
  using assms by blast

lemma a_loss_of_an_office_can_happen_for_a_circumstance_outside_a_persons_choice:
  fixes suffersLoss choseCondition :: "'p \<Rightarrow> bool"
    and officer :: "'p"
  assumes "suffersLoss officer"
    "\<not> choseCondition officer"
  shows "\<not> (\<forall> p. suffersLoss p \<longrightarrow> choseCondition p)"
  using assms by blast

lemma the_narrated_fate_of_someone_lacking_knowledge_does_not_demonstrate_personal_consent:
  fixes sharesOutcome ableToKnow consented :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "sharesOutcome child"
    "\<not> ableToKnow child"
    "\<forall> p. consented p \<longrightarrow> ableToKnow p"
  shows "sharesOutcome child \<and> \<not> consented child"
  using assms by blast

lemma classifying_every_choice_under_fear_as_wholly_involuntary_assumes_that_fear_excludes_any_contribution_by_the_agent:
  fixes underFear retainsChoice :: "'a \<Rightarrow> bool"
    and pressured :: "'a"
  assumes "underFear pressured"
    "retainsChoice pressured"
  shows "\<not> (\<forall> a. underFear a \<longrightarrow> \<not> retainsChoice a)"
  using assms by blast

lemma ambroses_image_of_peter_in_the_boat_with_judas_distinguishes_a_shared_disturbance_from_shared_intent:
  fixes affected intendedOtherFault :: "'p \<Rightarrow> bool"
    and peter :: "'p"
  assumes "affected peter"
    "\<not> intendedOtherFault peter"
  shows "\<not> (\<forall> p. affected p \<longrightarrow> intendedOtherFault p)"
  using assms by blast

lemma the_contrary_combines_the_link_from_strict_penalty_to_fault_with_augustines_link_from_fault_to_voluntariness:
  fixes strictlyPunitive presupposesFault presupposesWill :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. strictlyPunitive c \<longrightarrow> presupposesFault c"
    "\<forall> c. presupposesFault c \<longrightarrow> presupposesWill c"
  shows "\<forall> c. strictlyPunitive c \<longrightarrow> presupposesWill c"
  using assms by blast

lemma the_spiritual_fault_of_one_person_is_not_established_by_anothers_guilt:
  fixes ownFault sharesTemporalConsequence spiritualJudgment :: "'p \<Rightarrow> bool"
    and member :: "'p"
  assumes "sharesTemporalConsequence member"
    "\<not> ownFault member"
    "\<forall> p. spiritualJudgment p \<longrightarrow> ownFault p"
  shows "sharesTemporalConsequence member \<and> \<not> spiritualJudgment member"
  using assms by blast

lemma hidden_reasons_ascribed_to_divine_providence_cannot_supply_the_evidence_needed_for_a_human_judgment:
  fixes hiddenGround knownToHumanJudge usableAsEvidence :: "'c \<Rightarrow> bool"
    and caseAtIssue :: "'c"
  assumes "hiddenGround caseAtIssue"
    "\<forall> c. hiddenGround c \<longrightarrow> \<not> knownToHumanJudge c"
    "\<forall> c. usableAsEvidence c \<longrightarrow> knownToHumanJudge c"
  shows "\<not> usableAsEvidence caseAtIssue"
  using assms by blast

lemma the_reply_construes_shared_temporal_loss_under_a_different_description_from_a_childs_own_spiritual_guilt:
  fixes sharedLoss ownFault spiritualGuilt :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "sharedLoss child"
    "\<not> ownFault child"
    "\<forall> p. spiritualGuilt p \<longrightarrow> ownFault p"
  shows "\<not> (\<forall> p. sharedLoss p \<longrightarrow> spiritualGuilt p)"
  using assms by blast

lemma the_mixed_case_of_fear_preserves_actual_choice_without_implying_choice_independent_of_circumstances:
  fixes storm calm :: "'s"
    and cargo :: "'a"
    and chooses refuses :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "chooses storm cargo"
    "refuses calm cargo"
    "\<forall> s a. refuses s a \<longrightarrow> \<not> chooses s a"
  shows "chooses storm cargo \<and> storm \<noteq> calm \<and> \<not> (\<forall> s. chooses s cargo)"
  by (rule a_mixed_choice_retains_the_actual_course_and_the_qualified_refusal[where refuses=refuses]) (use assms in auto)+

lemma the_disturbance_of_the_other_apostles_can_be_shared_without_becoming_each_apostles_personal_fault:
  fixes medicinal presupposesOwnFault punitiveInStrictSense :: "'a \<Rightarrow> bool"
    and trial :: "'a"
  assumes "medicinal trial"
    "\<not> presupposesOwnFault trial"
    "\<forall> a. punitiveInStrictSense a \<longrightarrow> presupposesOwnFault a"
  shows "\<exists> a. medicinal a \<and> \<not> punitiveInStrictSense a"
  by (rule a_medicinal_hardship_does_not_alone_establish_personal_culpability[where presupposesOwnFault=presupposesOwnFault and trial=trial]) (use assms in auto)+

end
