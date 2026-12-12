theory Restitution_Instrumental_Causes_And_The_Borrowers_Consent_Disputed
  imports Gratitude_Compensable_Loss_And_Shared_Risk_Disputed
begin

lemma the_root_and_branches_analogy_from_romans_requires_a_transfer_of_the_roots_causal_role_to_money:
  fixes wrongfulSource owesReturn :: "'g \<Rightarrow> bool"
    and laterAcquisition :: "'g"
  assumes "wrongfulSource laterAcquisition"
    "\<forall> g. wrongfulSource g \<longrightarrow> owesReturn g"
  shows "owesReturn laterAcquisition"
  using assms by blast

lemma the_decretals_order_to_sell_property_is_distinct_from_transferring_title_in_the_whole_property:
  fixes subjectToSale creditorOwnsAll :: "'g \<Rightarrow> bool"
    and estate :: "'g"
  assumes "subjectToSale estate"
    "\<not> creditorOwnsAll estate"
  shows "\<not> (\<forall> g. subjectToSale g \<longrightarrow> creditorOwnsAll g)"
  using assms by blast

lemma the_third_objection_assumes_that_the_money_paid_exhausts_the_ground_of_title_to_what_is_acquired:
  fixes mustRestore :: "'g \<Rightarrow> bool"
    and funds product :: "'g"
  assumes "mustRestore funds"
    "mustRestore funds \<longrightarrow> mustRestore product"
  shows "mustRestore product"
  using assms by blast

lemma a_lawfully_earned_product_supplies_the_contrarys_counterexample_to_restitution_of_every_subsequent_gain:
  fixes laterAcquisition lawfulTitle mayRetain :: "'g \<Rightarrow> bool"
    and earnings :: "'g"
  assumes "laterAcquisition earnings"
    "lawfulTitle earnings"
    "\<forall> g. lawfulTitle g \<longrightarrow> mayRetain g"
  shows "\<exists> g. laterAcquisition g \<and> mayRetain g"
  using assms by blast

lemma the_root_provides_nourishment_as_an_active_cause_while_money_can_enter_an_enterprise_as_its_material:
  fixes materiallyInvolved activelyNourishes :: "'c \<Rightarrow> bool"
    and funds root :: "'c"
  assumes "materiallyInvolved funds"
    "\<not> activelyNourishes funds"
    "activelyNourishes root"
  shows "root \<noteq> funds \<and> \<not> (\<forall> c. materiallyInvolved c \<longrightarrow> activelyNourishes c)"
  using assms by metis

lemma a_property_sold_to_meet_a_smaller_debt_can_leave_a_positive_remainder_after_restitution:
  fixes proceeds debt :: nat assumes "debt < proceeds"
  shows "0 < proceeds - debt \<and> debt + (proceeds - debt) = proceeds" using assms by arith

lemma the_principal_source_of_a_workers_earnings_can_differ_from_the_source_of_a_landholders_crop:
  fixes sourceOf :: "'g \<Rightarrow> 's"
    and crop earnings :: "'g"
    and land industry :: "'s"
  assumes "sourceOf crop = land"
    "sourceOf earnings = industry"
    "land \<noteq> industry"
  shows "crop \<noteq> earnings"
  using assms by (rule the_fruit_of_anothers_property_and_the_product_of_work_have_different_grounds)

lemma the_objection_from_romans_depends_on_treating_a_borrowers_assent_to_assistance_as_consent_to_the_lenders_wrong:
  fixes requestsHelp approvesWrong culpable :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "requestsHelp request"
    "\<forall> a. requestsHelp a \<longrightarrow> approvesWrong a"
    "\<forall> a. approvesWrong a \<longrightarrow> culpable a"
  shows "culpable request"
  using assms by blast

lemma the_scandal_objection_requires_the_request_itself_to_induce_the_wrongful_charge:
  fixes inducesWrong activeScandal culpable :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "inducesWrong request"
    "\<forall> a. inducesWrong a \<longrightarrow> activeScandal a"
    "\<forall> a. activeScandal a \<longrightarrow> culpable a"
  shows "culpable request"
  using assms by blast

lemma the_analogy_from_entrusting_property_depends_on_treating_every_deposit_as_material_assistance_to_wrong:
  fixes deposit materiallyEnables inappropriate :: "'a \<Rightarrow> bool"
    and arrangement :: "'a"
  assumes "deposit arrangement"
    "\<forall> a. deposit a \<longrightarrow> materiallyEnables a"
    "\<forall> a. materiallyEnables a \<longrightarrow> inappropriate a"
  shows "inappropriate arrangement"
  using assms by blast

lemma the_contrary_distinguishes_the_person_suffering_an_injustice_from_the_person_doing_it:
  fixes suffersThisWrong commitsThisWrong :: "'p \<Rightarrow> bool"
    and borrower :: "'p"
  assumes "suffersThisWrong borrower"
    "\<not> commitsThisWrong borrower"
  shows "\<not> (\<forall> p. suffersThisWrong p \<longrightarrow> commitsThisWrong p)"
  using assms by blast

lemma seeking_the_loan_for_relief_does_not_itself_express_approval_of_the_extra_charge:
  fixes seeksRelief inducesWrong sharesWrongByInducement :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "seeksRelief request"
    "\<not> inducesWrong request"
    "\<forall> a. sharesWrongByInducement a \<longrightarrow> inducesWrong a"
  shows "seeksRelief request \<and> \<not> sharesWrongByInducement request"
  using assms by (rule receiving_a_loan_for_relief_need_not_intend_or_induce_the_lenders_wrong)

lemma the_occasion_for_lending_and_the_decision_to_add_an_unjust_term_have_different_objects:
  fixes occasionsLoan inducesWrong :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "occasionsLoan request"
    "\<not> inducesWrong request"
  shows "\<not> (\<forall> a. occasionsLoan a \<longrightarrow> inducesWrong a)"
  using assms by blast

lemma the_purpose_and_causal_contribution_of_a_deposit_matter_to_the_assessment_of_participation:
  fixes aimsToFacilitate suppliesMissingMeans participationOnTheseGrounds :: "'a \<Rightarrow> bool"
    and deposit :: "'a"
  assumes "\<not> aimsToFacilitate deposit"
    "\<not> suppliesMissingMeans deposit"
    "\<forall> a. participationOnTheseGrounds a \<longrightarrow> aimsToFacilitate a \<or> suppliesMissingMeans a"
  shows "\<not> participationOnTheseGrounds deposit"
  using assms by blast

end
