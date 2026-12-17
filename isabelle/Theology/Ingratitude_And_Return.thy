theory Ingratitude_And_Return
  imports Gratitude_And_Benefit
begin

lemma a_violation_of_the_debt_of_gratitude_can_be_a_moral_fault:
  fixes violatesGratitude opposesVirtue moralFault :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. violatesGratitude a \<longrightarrow> opposesVirtue a"
    "\<forall> a. opposesVirtue a \<longrightarrow> moralFault a"
  shows "\<forall> a. violatesGratitude a \<longrightarrow> moralFault a"
  using assms by blast

lemma failure_of_recognition_undermines_grateful_praise_and_return:
  fixes recognizes givesThanks returnsGratefully :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<forall> p. givesThanks p \<longrightarrow> recognizes p"
    "\<forall> p. returnsGratefully p \<longrightarrow> recognizes p"
    "\<not> recognizes person"
  shows "\<not> givesThanks person \<and> \<not> returnsGratefully person"
  using assms by blast

lemma failure_of_a_further_return_need_not_express_contempt:
  fixes omittedReturn contemptuous graveByContempt :: "'a \<Rightarrow> bool"
    and omission :: "'a"
  assumes "omittedReturn omission"
    "\<not> contemptuous omission"
    "\<forall> a. graveByContempt a \<longrightarrow> contemptuous a"
  shows "\<not> (\<forall> a. omittedReturn a \<longrightarrow> graveByContempt a)"
  using assms by blast

lemma the_absence_of_a_return_cannot_alone_establish_ingratitude:
  fixes grateful opportunity hasReturned :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "grateful recipient"
    "\<not> opportunity recipient"
    "\<forall> p. hasReturned p \<longrightarrow> opportunity p"
  shows "\<exists> p. grateful p \<and> \<not> hasReturned p"
  using assms by blast

end
