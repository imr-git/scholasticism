theory Justice_And_Loans
  imports Justice_In_Exchange
begin

lemma one_compensable_transfer_cannot_be_priced_twice_at_its_full_value:
  fixes principal :: nat
  assumes "0 < principal"
  shows "\<not> meets_due principal (principal + principal)"
  using assms unfolding meets_due_def by simp

lemma a_gratuitous_gift_is_distinguished_from_a_price_exacted_for_a_loan:
  fixes freelyGiven owedByLoan exactedAsPrice :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "freelyGiven gift"
    "\<not> owedByLoan gift"
    "\<forall> g. exactedAsPrice g \<longrightarrow> owedByLoan g"
  shows "freelyGiven gift \<and> \<not> exactedAsPrice gift"
  using assms by blast

lemma the_fruit_of_anothers_property_and_the_product_of_work_have_different_grounds:
  fixes source :: "'g \<Rightarrow> 's"
    and crop earnings :: "'g"
    and land industry :: "'s"
  assumes "source crop = land"
    "source earnings = industry"
    "land \<noteq> industry"
  shows "crop \<noteq> earnings"
  using assms by metis

lemma receiving_a_loan_for_relief_need_not_intend_or_induce_the_lenders_wrong:
  fixes seeksRelief inducesWrong sharesWrongByInducement :: "'a \<Rightarrow> bool"
    and request :: "'a"
  assumes "seeksRelief request"
    "\<not> inducesWrong request"
    "\<forall> a. sharesWrongByInducement a \<longrightarrow> inducesWrong a"
  shows "seeksRelief request \<and> \<not> sharesWrongByInducement request"
  using assms by blast

end
