theory Disobedience_And_Charity
  imports Obedience_And_Command
begin

lemma contempt_for_a_binding_divine_command_opposes_charity:
  fixes defiesBindingCommand contraryToCharity graveByKind :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. defiesBindingCommand a \<longrightarrow> contraryToCharity a"
    "\<forall> a. contraryToCharity a \<longrightarrow> graveByKind a"
  shows "\<forall> a. defiesBindingCommand a \<longrightarrow> graveByKind a"
  using assms by blast

lemma the_rank_of_the_commanding_authority_can_differentiate_disobedience:
  fixes higherAuthority strongerDebt graverBreach :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and higher lower :: "'a"
  assumes "higherAuthority higher lower"
    "\<forall> a c. higherAuthority a c \<longrightarrow> strongerDebt a c"
    "\<forall> a c. strongerDebt a c \<longrightarrow> graverBreach a c"
  shows "graverBreach higher lower"
  using assms by blast

end
