theory Moral_Ceremonial_Obligation
  imports Moral_Ritual_Reasons
begin

lemma worship_can_precede_ceremonial_legislation:
  fixes worship prescribedByMoses mosaicPrecept :: "'r \<Rightarrow> bool"
    and rite :: "'r"
  assumes "worship rite"
    "\<not> prescribedByMoses rite"
    "\<forall> x. mosaicPrecept x \<longrightarrow> prescribedByMoses x"
  shows "worship rite \<and> \<not> mosaicPrecept rite"
  using assms by blast

lemma ritual_cleansing_and_the_remission_of_guilt_are_distinct:
  fixes removesImpediment admitsToWorship confersGrace justifiesByOwnPower :: "'r \<Rightarrow> bool"
    and rite :: "'r"
  assumes "removesImpediment rite"
    "\<forall> x. removesImpediment x \<longrightarrow> admitsToWorship x"
    "\<not> confersGrace rite"
    "\<forall> x. justifiesByOwnPower x \<longrightarrow> confersGrace x"
  shows "admitsToWorship rite \<and> \<not> justifiesByOwnPower rite"
  using assms by blast

lemma a_sign_of_future_fulfillment_ceases_to_fit_once_fulfilled:
  fixes professesStillFuture appropriateAfterFulfillment :: "'r \<Rightarrow> bool"
    and rite :: "'r"
  assumes "professesStillFuture rite"
    "\<forall> x. appropriateAfterFulfillment x \<longrightarrow> \<not> professesStillFuture x"
  shows "\<not> appropriateAfterFulfillment rite"
  using assms by blast

lemma ritual_profession_can_be_assessed_for_truth:
  fixes assertsFuture fulfilled incompatible falseProfession :: "'r \<Rightarrow> bool"
    and rite :: "'r"
  assumes "assertsFuture rite"
    "fulfilled rite"
    "\<forall> x. assertsFuture x \<longrightarrow> fulfilled x \<longrightarrow> incompatible x"
    "\<forall> x. incompatible x \<longrightarrow> falseProfession x"
  shows "falseProfession rite"
  using assms by blast

end
