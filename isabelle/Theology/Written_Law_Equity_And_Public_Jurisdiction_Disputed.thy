theory Written_Law_Equity_And_Public_Jurisdiction_Disputed
  imports Suspicion_Standards_Of_Evidence_And_Favorable_Interpretation_Disputed Moral_Force_Of_Law
begin

lemma isaiahs_reference_to_unjust_decrees_challenges_an_unqualified_requirement_to_follow_all_written_rules:
  fixes written unjust obligatory :: "'r \<Rightarrow> bool"
    and decree :: "'r"
  assumes "written decree \<and> unjust decree"
    "\<forall> r. unjust r \<longrightarrow> \<not> obligatory r"
  shows "\<not> (\<forall> r. written r \<longrightarrow> obligatory r)"
  using assms by blast

lemma a_general_written_rule_that_leaves_a_singular_case_undetermined_cannot_by_itself_determine_every_particular_judgment:
  fixes determinedByText needsJudgment :: "'c \<Rightarrow> bool"
    and exceptional :: "'c"
  assumes "needsJudgment exceptional"
    "\<not> determinedByText exceptional"
  shows "\<not> (\<forall> c. needsJudgment c \<longrightarrow> determinedByText c)"
  using assms by blast

lemma divergence_between_a_literal_application_and_the_legislators_intended_result_tests_an_unqualified_literal_rule:
  fixes literal intended :: "'c \<Rightarrow> 'r"
    and exceptionCase :: "'c"
  assumes "literal exceptionCase \<noteq> intended exceptionCase"
  shows "\<not> (\<forall> c. literal c = intended c)"
  using assms by blast

lemma augustine_distinguishes_the_decision_to_institute_a_temporal_law_from_a_judges_commission_to_apply_it:
  fixes applies mayRevise :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and official :: "'p"
    and settledLaw :: "'r"
  assumes "applies official settledLaw"
    "\<not> mayRevise official settledLaw"
  shows "\<not> (\<forall> p r. applies p r \<longrightarrow> mayRevise p r)"
  using assms by blast

lemma an_enacted_text_contrary_to_natural_justice_lacks_the_justice_required_for_its_application:
  fixes enacted violatesNaturalJustice just :: "'r \<Rightarrow> bool"
    and rule :: "'r"
  assumes "enacted rule"
    "violatesNaturalJustice rule"
    "\<forall> r. just r \<longrightarrow> \<not> violatesNaturalJustice r"
  shows "enacted rule \<and> \<not> just rule"
  using assms by (rule public_enactment_cannot_by_itself_make_a_rule_just_if_its_content_conflicts_with_natural_justice)

lemma equity_can_direct_an_exception_to_the_letter_in_an_urgent_case_where_the_common_purpose_would_be_frustrated:
  fixes literalHarms urgent cannotConsult exemptLiteral :: "'a \<Rightarrow> bool"
    and emergency :: "'a"
  assumes "literalHarms emergency"
    "urgent emergency"
    "\<forall> x. urgent x \<longrightarrow> cannotConsult x"
    "\<forall> x. literalHarms x \<longrightarrow> cannotConsult x \<longrightarrow> exemptLiteral x"
  shows "exemptLiteral emergency"
  using assms by (rule urgent_exception_follows_the_purpose_of_the_common_rule)

lemma in_an_exceptional_case_a_ruling_according_to_the_legislators_intent_can_differ_from_the_letter:
  fixes literal equitable legislativeIntent :: "'c \<Rightarrow> 'r"
    and exceptional :: "'c"
  assumes "equitable exceptional = legislativeIntent exceptional"
    "literal exceptional \<noteq> legislativeIntent exceptional"
  shows "equitable exceptional \<noteq> literal exceptional"
  using assms by metis

lemma independence_of_truth_from_the_speaker_does_not_itself_transfer_to_public_jurisdiction_without_an_analogy_premise:
  fixes givesTrueFinding authorizedToBind :: "'p \<Rightarrow> bool"
    and privatePerson :: "'p"
  assumes "givesTrueFinding privatePerson"
    "\<forall> p. givesTrueFinding p \<longrightarrow> authorizedToBind p"
  shows "authorizedToBind privatePerson"
  using assms by blast

lemma the_challenge_from_moses_and_phinehas_depends_on_praise_of_the_act_and_on_excluding_any_commission:
  fixes commended hasCommission :: "'e \<Rightarrow> bool"
    and narratedAct :: "'e"
  assumes "commended narratedAct"
    "\<not> hasCommission narratedAct"
  shows "\<not> (\<forall> e. commended e \<longrightarrow> hasCommission e)"
  using assms by blast

lemma the_historical_objection_about_prelates_requires_the_pertinent_temporal_matter_to_lie_outside_their_jurisdiction:
  fixes temporal withinPrelatesCharge :: "'c \<Rightarrow> bool"
    and dispute :: "'c"
  assumes "temporal dispute"
    "\<forall> c. temporal c \<longrightarrow> \<not> withinPrelatesCharge c"
  shows "\<not> withinPrelatesCharge dispute"
  using assms by blast

lemma assimilating_defects_of_learning_and_jurisdiction_would_erase_the_distinction_on_which_usurpation_depends:
  fixes calledUsurpation :: "'c \<Rightarrow> bool"
    and insufficientLearning noCommission :: "'c"
  assumes "calledUsurpation insufficientLearning \<longleftrightarrow> calledUsurpation noCommission"
    "\<not> calledUsurpation insufficientLearning"
  shows "\<not> calledUsurpation noCommission"
  using assms by blast

lemma pauls_question_about_anothers_servant_tests_the_jurisdiction_of_the_person_giving_the_ruling:
  fixes entrustedTo bindsByJudgment :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and official otherPerson :: "'p"
  assumes "\<not> entrustedTo official otherPerson"
    "\<forall> p q. bindsByJudgment p q \<longrightarrow> entrustedTo p q"
  shows "\<not> bindsByJudgment official otherPerson"
  using assms by blast

lemma truth_in_the_content_of_a_statement_does_not_give_its_speaker_the_authority_to_bind_another_person:
  fixes statesTruth canBind holdsOffice :: "'p \<Rightarrow> bool"
    and privatePerson :: "'p"
  assumes "statesTruth privatePerson"
    "\<not> holdsOffice privatePerson"
    "\<forall> p. canBind p \<longrightarrow> holdsOffice p"
  shows "statesTruth privatePerson \<and> \<not> canBind privatePerson"
  using assms by blast

lemma augustines_reading_can_treat_an_early_deed_as_faulty_while_recognizing_a_disposition_relevant_to_a_later_vocation:
  fixes faulty signifiesLaterVocation licit :: "'e \<Rightarrow> bool"
    and episode :: "'e"
  assumes "faulty episode \<and> signifiesLaterVocation episode"
    "\<forall> e. faulty e \<longrightarrow> \<not> licit e"
  shows "signifiesLaterVocation episode \<and> \<not> licit episode"
  using assms by blast

lemma a_delegated_temporal_matter_can_fall_within_an_office_without_giving_the_office_general_control_over_every_temporal_matter:
  fixes temporal delegated withinCharge :: "'c \<Rightarrow> bool"
    and first second :: "'c"
  assumes "temporal first \<and> delegated first"
    "temporal second \<and> \<not> withinCharge second"
    "\<forall> c. delegated c \<longrightarrow> withinCharge c"
  shows "withinCharge first \<and> \<not> (\<forall> c. temporal c \<longrightarrow> withinCharge c)"
  using assms by blast

lemma a_judgment_defective_in_reasoning_can_still_possess_the_authority_whose_absence_constitutes_usurpation:
  "\<exists>j. judicial_authority j \<and> \<not> admissible_judgment j"
proof -
  have example: "\<exists>j. just_disposition j \<and> judicial_authority j \<and> \<not> admissible_judgment j"
    by (rule right_disposition_and_authority_still_require_sound_reason)
  from example show ?thesis by blast
qed

end
