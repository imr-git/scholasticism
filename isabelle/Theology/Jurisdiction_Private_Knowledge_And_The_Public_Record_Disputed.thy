theory Jurisdiction_Private_Knowledge_And_The_Public_Record_Disputed
  imports Comparison_Of_Loss_Shame_And_Personal_Injury_Disputed Justice_And_Judicial_Office
begin

lemma daniels_case_challenges_a_requirement_of_ordinary_superiority_in_every_judgment:
  fixes ordinarySuperior renderedJudgment :: "'p \<Rightarrow> bool"
    and daniel :: "'p"
  assumes "renderedJudgment daniel"
    "\<not> ordinarySuperior daniel"
  shows "\<not> (\<forall> p. renderedJudgment p \<longrightarrow> ordinarySuperior p)"
  using assms by blast

lemma the_objection_from_christs_submission_distinguishes_appearance_before_a_tribunal_from_natural_inferiority:
  fixes appearedBeforeTribunal naturallyInferior :: "'p \<Rightarrow> bool"
    and christ :: "'p"
  assumes "appearedBeforeTribunal christ"
    "\<not> naturallyInferior christ"
  shows "\<not> (\<forall> p. appearedBeforeTribunal p \<longrightarrow> naturallyInferior p)"
  using assms by blast

lemma territorial_forum_and_usual_personal_jurisdiction_need_not_choose_the_same_official:
  fixes localForum ordinaryForum :: "'c \<Rightarrow> 'p"
    and matter :: "'c"
    and localOfficer homeOfficer :: "'p"
  assumes "localForum matter = localOfficer"
    "ordinaryForum matter = homeOfficer"
    "localOfficer \<noteq> homeOfficer"
  shows "localForum matter \<noteq> ordinaryForum matter"
  using assms by metis

lemma gregorys_reading_of_deuteronomy_protects_a_matter_committed_to_anothers_charge:
  fixes ordinary commissioned bindingJudgment :: "'p \<Rightarrow> bool"
    and judge :: "'p"
  assumes "\<not> ordinary judge"
    "\<not> commissioned judge"
    "\<forall> p. bindingJudgment p \<longrightarrow> ordinary p \<or> commissioned p"
  shows "\<not> bindingJudgment judge"
  using assms by (rule a_commission_or_an_ordinary_office_must_reach_the_person_judged)

lemma a_divine_commission_explains_daniels_case_without_conferring_an_ordinary_office:
  fixes ordinary speciallyCommissioned authorizedForCase :: "'p \<Rightarrow> bool"
    and daniel :: "'p"
  assumes "\<not> ordinary daniel"
    "speciallyCommissioned daniel"
    "\<forall> p. speciallyCommissioned p \<longrightarrow> authorizedForCase p"
  shows "authorizedForCase daniel \<and> \<not> ordinary daniel"
  using assms by blast

lemma voluntary_submission_to_arbitration_can_give_a_hearing_a_basis_without_general_jurisdiction:
  fixes chosenAsArbiter ordinarySuperior hearingByConsent :: "'p \<Rightarrow> bool"
    and arbiter :: "'p"
  assumes "chosenAsArbiter arbiter"
    "\<not> ordinarySuperior arbiter"
    "\<forall> p. chosenAsArbiter p \<longrightarrow> hearingByConsent p"
  shows "hearingByConsent arbiter \<and> \<not> ordinarySuperior arbiter"
  using assms by blast

lemma an_exemption_for_one_subject_matter_does_not_transfer_to_every_case_of_the_same_person:
  fixes exempt :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and person :: "'p"
    and administration ordinaryMatter :: "'c"
  assumes "exempt person administration"
    "\<not> exempt person ordinaryMatter"
  shows "administration \<noteq> ordinaryMatter \<and> \<not> (\<forall> c. exempt person c)"
  using assms by metis

lemma false_testimony_makes_it_possible_for_the_proposed_record_and_the_truth_to_diverge:
  fixes alleged trueOfCase :: "'f \<Rightarrow> bool"
    and falseWitnessClaim :: "'f"
  assumes "alleged falseWitnessClaim"
    "\<not> trueOfCase falseWitnessClaim"
  shows "\<not> (\<forall> f. alleged f \<longrightarrow> trueOfCase f)"
  using assms by blast

lemma the_divine_judgment_analogy_requires_a_bridge_from_unmediated_truth_to_the_human_office:
  fixes judgesByKnownTruth holdsDivineMode requiredUnmediated :: "'p \<Rightarrow> bool"
    and judge :: "'p"
  assumes "judgesByKnownTruth judge"
    "\<forall> p. judgesByKnownTruth p \<longrightarrow> holdsDivineMode p"
    "\<forall> p. holdsDivineMode p \<longrightarrow> requiredUnmediated p"
  shows "requiredUnmediated judge"
  using assms by blast

lemma the_appeal_to_manifest_facts_requires_a_claim_about_who_can_see_them:
  fixes apparentToJudge publicManifest warrantsOrdinaryProofException :: "'f \<Rightarrow> bool"
    and fact :: "'f"
  assumes "apparentToJudge fact"
    "\<forall> f. apparentToJudge f \<longrightarrow> publicManifest f"
    "\<forall> f. publicManifest f \<longrightarrow> warrantsOrdinaryProofException f"
  shows "warrantsOrdinaryProofException fact"
  using assms by blast

lemma the_conscience_objection_presupposes_that_private_knowledge_supplies_the_relevant_practical_judgment:
  fixes againstPrivateKnowledge againstConscience sinful :: "'a \<Rightarrow> bool"
    and ruling :: "'a"
  assumes "againstPrivateKnowledge ruling"
    "\<forall> a. againstPrivateKnowledge a \<longrightarrow> againstConscience a"
    "\<forall> a. againstConscience a \<longrightarrow> sinful a"
  shows "sinful ruling"
  using assms by blast

lemma augustines_account_places_public_rules_above_the_judges_unsupported_personal_arbitrament:
  fixes consistentWithLaw goodJudgment :: "'a \<Rightarrow> bool"
    and ruling :: "'a"
  assumes "\<not> consistentWithLaw ruling"
    "\<forall> a. goodJudgment a \<longrightarrow> consistentWithLaw a"
  shows "\<not> goodJudgment ruling"
  using assms by blast

lemma the_question_submitted_in_deuteronomy_limits_what_the_judges_answer_in_that_passage:
  fixes submitted partOfAnswer :: "'f \<Rightarrow> bool"
    and extraneous :: "'f"
  assumes "\<forall> f. partOfAnswer f \<longrightarrow> submitted f"
    "\<not> submitted extraneous"
  shows "\<not> partOfAnswer extraneous"
  using assms by blast

lemma gods_own_authority_and_a_delegated_human_office_have_different_epistemic_conditions:
  fixes ownAuthority delegated :: "'p \<Rightarrow> bool"
    and christ officer :: "'p"
  assumes "ownAuthority christ"
    "delegated officer"
    "\<forall> p. delegated p \<longrightarrow> \<not> ownAuthority p"
  shows "christ \<noteq> officer"
  using assms by metis

lemma only_joint_manifestness_meets_the_replys_two_sided_condition:
  fixes judge publicView :: bool
  shows "(judge \<and> publicView) = ((judge, publicView) = (True, True))"
  by auto

lemma private_knowledge_does_not_automatically_become_knowledge_available_to_the_judicial_conscience:
  fixes personallyKnown establishedOnRecord :: "'f \<Rightarrow> bool"
    and fact :: "'f"
  assumes "personallyKnown fact"
    "\<not> establishedOnRecord fact"
  shows "\<not> (\<forall> f. personallyKnown f \<longrightarrow> establishedOnRecord f)"
  using assms by (rule private_knowledge_and_evidence_available_to_a_public_office_can_differ)

end
