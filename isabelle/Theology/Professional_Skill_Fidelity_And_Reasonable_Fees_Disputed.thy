theory Professional_Skill_Fidelity_And_Reasonable_Fees_Disputed
  imports Advocacy_Almsgiving_And_The_Offices_Of_Mercy_Disputed
begin

lemma the_medical_analogy_in_the_objection_transfers_praise_for_skill_to_praise_for_the_use_made_of_it:
  fixes showsSkill morallyPraiseworthy :: "'a \<Rightarrow> bool"
    and undertaking :: "'a"
  assumes "showsSkill undertaking"
    "\<forall> a. showsSkill a \<longrightarrow> morallyPraiseworthy a"
  shows "morallyPraiseworthy undertaking"
  using assms by blast

lemma the_ban_on_betraying_a_client_does_not_by_itself_settle_whether_an_advocate_can_withdraw:
  fixes endsRepresentation betraysClient :: "'a \<Rightarrow> bool"
    and withdrawal :: "'a"
  assumes "endsRepresentation withdrawal"
    "\<not> betraysClient withdrawal"
  shows "\<not> (\<forall> a. endsRepresentation a \<longrightarrow> betraysClient a)"
  using assms by blast

lemma the_objection_about_means_and_ends_needs_moral_permission_for_its_comparison_case:
  fixes claimsCommonAim falselyAccuses lawful :: "'a \<Rightarrow> bool"
    and claim :: "'a"
  assumes "claimsCommonAim claim"
    "falselyAccuses claim"
    "\<forall> a. lawful a \<longrightarrow> \<not> falselyAccuses a"
  shows "claimsCommonAim claim \<and> \<not> lawful claim"
  using assms by (rule seeking_a_common_good_does_not_justify_a_false_accusation)

lemma the_chronicles_reproof_is_applied_to_knowingly_helping_an_unjust_claim:
  fixes knowinglySupportsInjustice aidsWrongdoing reproved :: "'a \<Rightarrow> bool"
    and representation :: "'a"
  assumes "knowinglySupportsInjustice representation"
    "\<forall> a. knowinglySupportsInjustice a \<longrightarrow> aidsWrongdoing a"
    "\<forall> a. aidsWrongdoing a \<longrightarrow> reproved a"
  shows "reproved representation"
  using assms by blast

lemma technical_excellence_in_an_undertaking_can_coexist_with_injustice_toward_a_third_party:
  fixes expertPerformance wrongsThirdParty just :: "'a \<Rightarrow> bool"
    and caseInPoint :: "'a"
  assumes "expertPerformance caseInPoint"
    "wrongsThirdParty caseInPoint"
    "\<forall> a. just a \<longrightarrow> \<not> wrongsThirdParty a"
  shows "expertPerformance caseInPoint \<and> \<not> just caseInPoint"
  using assms by blast

lemma termination_of_representation_can_preserve_fidelity_after_an_advocate_discovers_the_injustice_of_a_claim:
  fixes endsSupport preservesConfidence breachesFidelity :: "'a \<Rightarrow> bool"
    and withdrawal :: "'a"
  assumes "endsSupport withdrawal"
    "preservesConfidence withdrawal"
    "\<not> breachesFidelity withdrawal"
  shows "\<exists> a. endsSupport a \<and> preservesConfidence a \<and> \<not> breachesFidelity a"
  using assms by blast

lemma the_obligation_of_fidelity_survives_opposition_between_the_parties_to_a_case:
  fixes opponent promiseMade pledgeBinds :: "'p \<Rightarrow> bool"
    and other :: "'p"
  assumes "opponent other"
    "promiseMade other"
    "\<forall> p. promiseMade p \<longrightarrow> pledgeBinds p"
  shows "\<exists> p. opponent p \<and> pledgeBinds p"
  using assms by (rule a_promise_to_an_opponent_still_binds)

lemma the_objection_from_luke_treats_every_occasion_for_advocacy_as_an_act_of_gratuitous_mercy:
  fixes offeredAsMercy seeksHumanRepayment appropriateAim :: "'a \<Rightarrow> bool"
    and service :: "'a"
  assumes "offeredAsMercy service"
    "seeksHumanRepayment service"
    "\<forall> a. offeredAsMercy a \<longrightarrow> seeksHumanRepayment a \<longrightarrow> \<not> appropriateAim a"
  shows "\<not> appropriateAim service"
  using assms by blast

lemma the_spiritual_goods_objection_assumes_that_a_fee_for_labor_prices_the_knowledge_itself:
  fixes pricesKnowledge monetaryExchange acceptable :: "'a \<Rightarrow> bool"
    and fee :: "'a"
  assumes "pricesKnowledge fee"
    "monetaryExchange fee"
    "\<forall> a. pricesKnowledge a \<longrightarrow> monetaryExchange a \<longrightarrow> \<not> acceptable a"
  shows "\<not> acceptable fee"
  using assms by blast

lemma the_comparison_with_judges_and_witnesses_assumes_that_every_participant_holds_the_same_office:
  fixes mayTakePrivateFee :: "'o \<Rightarrow> bool"
    and judge advocate :: "'o"
  assumes "\<not> mayTakePrivateFee judge"
    "mayTakePrivateFee advocate \<longrightarrow> mayTakePrivateFee judge"
  shows "\<not> mayTakePrivateFee advocate"
  using assms by blast

lemma augustines_letter_to_macedonius_supplies_a_case_of_lawful_payment_for_just_counsel:
  fixes compensated just :: "'a \<Rightarrow> bool"
    and counsel :: "'a"
  assumes "compensated counsel"
    "just counsel"
  shows "\<not> (\<forall> a. compensated a \<longrightarrow> \<not> just a)"
  using assms by blast

lemma a_service_that_can_be_given_freely_need_not_be_owed_gratuitously_in_every_case:
  fixes canGiveFreely owesGratuitously :: "'a \<Rightarrow> bool"
    and saleableGood :: "'a"
  assumes "canGiveFreely saleableGood"
    "\<not> owesGratuitously saleableGood"
  shows "\<not> (\<forall> a. canGiveFreely a \<longrightarrow> owesGratuitously a)"
  using assms by blast

lemma the_labor_of_applying_legal_knowledge_and_the_knowledge_itself_can_be_distinct_objects_of_payment:
  fixes paidFor :: "'o \<Rightarrow> bool"
    and labor knowledge :: "'o"
  assumes "paidFor labor"
    "\<not> paidFor knowledge"
  shows "labor \<noteq> knowledge"
  using assms by metis

lemma reimbursement_of_the_same_expense_is_invariant_under_the_truth_value_of_a_witnesses_report:
  "\<exists>reimburse :: nat \<Rightarrow> bool \<Rightarrow> nat.
    (\<forall>cost. reimburse cost True = reimburse cost False) \<and> reimburse 1 True \<noteq> reimburse 2 True"
  by (rule exI[of _ "\<lambda>cost _. cost"], simp)

end
