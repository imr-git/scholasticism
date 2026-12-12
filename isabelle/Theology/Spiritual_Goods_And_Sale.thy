theory Spiritual_Goods_And_Sale
  imports Sacred_Things_And_Reverence
begin

lemma a_spiritual_gift_outside_earthly_pricing_is_not_proper_matter_for_sale:
  fixes saleable :: "'g \<Rightarrow> bool"
    and equivalentPrice :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and gift :: "'g"
  assumes "\<forall> g. saleable g \<longrightarrow> (\<exists> p. equivalentPrice g p)"
    "\<forall> p. \<not> equivalentPrice gift p"
  shows "\<not> saleable gift"
  using assms by blast

datatype ground_of_payment = Price_Of_Grace | Ministers_Support

record religious_transfer =
  transfer_amount :: nat
  transfer_ground :: ground_of_payment

definition treats_grace_as_sale :: "religious_transfer \<Rightarrow> bool" where
  "treats_grace_as_sale t = (transfer_ground t = Price_Of_Grace)"
lemma equal_payments_can_differ_as_price_and_maintenance:
  "\<exists>a b. transfer_amount a = amount \<and> transfer_amount b = amount \<and>
     treats_grace_as_sale a \<and> \<not> treats_grace_as_sale b"
  by (intro exI[where x="\<lparr> transfer_amount = amount, transfer_ground = Price_Of_Grace \<rparr>"]
            exI[where x="\<lparr> transfer_amount = amount, transfer_ground = Ministers_Support \<rparr>"])
     (simp add: treats_grace_as_sale_def)

lemma withholding_a_spiritual_service_until_payment_changes_the_transaction:
  fixes withheldUntilPaid conditionalExchange freeMinistration :: "'a \<Rightarrow> bool"
    and service :: "'a"
  assumes "withheldUntilPaid service"
    "\<forall> a. withheldUntilPaid a \<longrightarrow> conditionalExchange a"
    "\<forall> a. freeMinistration a \<longrightarrow> \<not> conditionalExchange a"
  shows "\<not> freeMinistration service"
  using assms by blast

lemma sale_of_an_inseparable_benefit_would_subject_spiritual_office_to_sale:
  fixes inseparableFromOffice sold subjectsOfficeToSale lawfullySold :: "'g \<Rightarrow> bool"
    and benefice :: "'g"
  assumes "inseparableFromOffice benefice"
    "\<forall> g. inseparableFromOffice g \<longrightarrow> sold g \<longrightarrow> subjectsOfficeToSale g"
    "\<forall> g. lawfullySold g \<longrightarrow> sold g"
    "\<forall> g. lawfullySold g \<longrightarrow> \<not> subjectsOfficeToSale g"
  shows "\<not> lawfullySold benefice"
  using assms by blast

lemma a_temporal_service_can_function_as_the_price_of_a_spiritual_good:
  fixes tradedForTemporalService tradedForConsideration simoniacal :: "'a \<Rightarrow> bool"
    and grant :: "'a"
  assumes "tradedForTemporalService grant"
    "\<forall> a. tradedForTemporalService a \<longrightarrow> tradedForConsideration a"
    "\<forall> a. tradedForConsideration a \<longrightarrow> simoniacal a"
  shows "simoniacal grant"
  using assms by blast

lemma a_steward_cannot_confer_a_title_contrary_to_the_owners_instructions:
  fixes acquiredForPrice respectsOwnersMandate mayRetain :: "'g \<Rightarrow> bool"
    and appointment :: "'g"
  assumes "acquiredForPrice appointment"
    "\<forall> g. acquiredForPrice g \<longrightarrow> \<not> respectsOwnersMandate g"
    "\<forall> g. mayRetain g \<longrightarrow> respectsOwnersMandate g"
  shows "\<not> mayRetain appointment"
  using assms by blast

end
