theory Lending_Principal_And_The_Meaning_Of_Use_Disputed
  imports Disclosure_Present_Value_And_The_End_Of_Trade_Disputed Justice_And_Loans
begin

lemma the_objection_from_lukes_parable_requires_taking_a_speakers_words_as_a_literal_model_for_the_loan:
  fixes literallyExemplary permitted :: "'a \<Rightarrow> bool"
    and transaction :: "'a"
  assumes "literallyExemplary transaction"
    "\<forall> a. literallyExemplary a \<longrightarrow> permitted a"
  shows "permitted transaction"
  using assms by blast

lemma the_two_passages_in_deuteronomy_support_the_objection_only_on_a_particular_reading_of_legal_permission:
  fixes mentionedAsPermitted approved :: "'c \<Rightarrow> bool"
    and transaction :: "'c"
  assumes "mentionedAsPermitted transaction"
    "\<forall> c. mentionedAsPermitted c \<longrightarrow> approved c"
  shows "approved transaction"
  using assms by blast

lemma the_objection_from_civil_law_uses_civil_permission_as_a_sufficient_measure_of_justice:
  fixes tolerated just :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "tolerated practice"
    "\<forall> a. tolerated a \<longrightarrow> just a"
  shows "just practice"
  using assms by blast

lemma the_objection_treats_the_two_clauses_in_luke_six_as_counsels_in_the_same_respect:
  fixes mereCounsel omissionForbidden :: "'a \<Rightarrow> bool"
    and foregoingPremium :: "'a"
  assumes "mereCounsel foregoingPremium"
    "\<forall> a. mereCounsel a \<longrightarrow> \<not> omissionForbidden a"
  shows "\<not> omissionForbidden foregoingPremium"
  using assms by blast

lemma no_general_duty_to_lend_does_not_by_itself_create_a_separately_priceable_good:
  fixes freeToDecline separateUseClaim :: "'c \<Rightarrow> bool"
    and loan :: "'c"
  assumes "freeToDecline loan"
    "\<not> separateUseClaim loan"
  shows "\<not> (\<forall> c. freeToDecline c \<longrightarrow> separateUseClaim c)"
  using assms by blast

lemma silver_in_common_does_not_settle_the_principal_use_of_the_coin_and_the_vessel:
  fixes material :: "'g \<Rightarrow> 'm"
    and principalUse :: "'g \<Rightarrow> 'u"
    and coin vessel :: "'g"
    and silver :: "'m"
  assumes "material coin = silver"
    "material vessel = silver"
    "principalUse coin \<noteq> principalUse vessel"
  shows "material coin = material vessel \<and> principalUse coin \<noteq> principalUse vessel"
  using assms by metis

lemma consenting_to_a_term_in_need_and_freely_giving_a_gift_are_different_descriptions:
  fixes acceptedTerms freelyGivenGift lawfulReceipt :: "'a \<Rightarrow> bool"
    and payment :: "'a"
  assumes "acceptedTerms payment"
    "\<forall> a. acceptedTerms a \<longrightarrow> freelyGivenGift a"
    "\<forall> a. freelyGivenGift a \<longrightarrow> lawfulReceipt a"
  shows "lawfulReceipt payment"
  using assms by blast

lemma the_exodus_text_addresses_a_lender_who_would_burden_a_poor_neighbor:
  fixes burdensPoorBorrower forbiddenByExodus :: "'c \<Rightarrow> bool"
    and caseInText :: "'c"
  assumes "burdensPoorBorrower caseInText"
    "\<forall> c. burdensPoorBorrower c \<longrightarrow> forbiddenByExodus c"
  shows "forbiddenByExodus caseInText"
  using assms by blast

lemma a_spiritual_increase_for_the_recipient_can_be_intended_without_an_increase_in_the_lenders_wealth:
  fixes intendedForRecipient enrichesLender :: "'e \<Rightarrow> bool"
    and spiritualGrowth :: "'e"
  assumes "intendedForRecipient spiritualGrowth"
    "\<not> enrichesLender spiritualGrowth"
  shows "\<not> (\<forall> e. intendedForRecipient e \<longrightarrow> enrichesLender e)"
  using assms by blast

lemma the_promise_that_a_people_will_be_able_to_lend_does_not_entail_approval_of_a_charge_for_lending:
  fixes canLend approvesPremium :: "'c \<Rightarrow> bool"
    and promisedProsperity :: "'c"
  assumes "canLend promisedProsperity"
    "\<not> approvesPremium promisedProsperity"
  shows "\<not> (\<forall> c. canLend c \<longrightarrow> approvesPremium c)"
  using assms by blast

lemma the_limits_of_civil_discipline_distinguish_toleration_of_a_loan_term_from_its_moral_approval:
  fixes vice withinPublicCapacity prohibited :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "vice practice"
    "\<not> withinPublicCapacity practice"
    "\<forall> a. prohibited a \<longrightarrow> withinPublicCapacity a"
  shows "\<not> (\<forall> a. vice a \<longrightarrow> prohibited a)"
  using assms by (rule civil_prohibition_need_not_cover_every_vice)

lemma a_counsel_to_undertake_a_loan_and_a_precept_governing_its_terms_can_have_distinct_fields_of_application:
  fixes mustLend ifLendingMustAvoidPremium :: "'c \<Rightarrow> bool"
    and occasion :: "'c"
  assumes "\<not> mustLend occasion"
    "ifLendingMustAvoidPremium occasion"
  shows "\<not> (\<forall> c. ifLendingMustAvoidPremium c \<longrightarrow> mustLend c)"
  using assms by blast

lemma any_positive_extra_charge_exceeds_the_single_equal_return_in_the_consumptive_loan_model:
  fixes principal extra :: nat assumes "0 < extra"
  shows "principal < principal + extra \<and> principal + extra \<noteq> principal" using assms by arith

lemma an_individual_coin_can_have_a_nonconsumptive_use_distinct_from_its_spending_as_money:
  fixes consumes :: "'g \<Rightarrow> 'u \<Rightarrow> bool"
    and coin :: "'g"
    and spending displayUse :: "'u"
  assumes "consumes coin spending"
    "\<not> consumes coin displayUse"
  shows "spending \<noteq> displayUse"
  using assms by metis

lemma the_earlier_analysis_of_conditional_choice_explains_why_an_agreement_under_need_does_not_establish_an_unconditional_gift:
  fixes chooses refuses :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
    and necessity unconstrained :: "'s"
    and contractTerm :: "'a"
  assumes "chooses necessity contractTerm"
    "refuses unconstrained contractTerm"
    "\<forall> s a. refuses s a \<longrightarrow> \<not> chooses s a"
  shows "chooses necessity contractTerm \<and> \<not> chooses unconstrained contractTerm \<and> necessity \<noteq> unconstrained"
  using assms by (rule fear_changes_the_circumstances_of_choice)

end
