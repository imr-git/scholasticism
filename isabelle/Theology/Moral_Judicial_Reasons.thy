theory Moral_Judicial_Reasons
  imports Moral_Judicial_Law
begin

lemma the_mosaic_polity_combines_three_features_of_government:
  fixes chief qualifiedLeaders publicElection mixed :: "'c \<Rightarrow> bool"
    and polity :: "'c"
  assumes "chief polity"
    "qualifiedLeaders polity"
    "publicElection polity"
    "\<forall> x. chief x \<longrightarrow> qualifiedLeaders x \<longrightarrow> publicElection x \<longrightarrow> mixed x"
  shows "mixed polity"
  using assms by blast

lemma shared_use_can_qualify_private_holding:
  fixes privatelyHeld reliefDue sharedUse :: "'g \<Rightarrow> bool"
    and produce :: "'g"
  assumes "privatelyHeld produce"
    "reliefDue produce"
    "\<forall> x. reliefDue x \<longrightarrow> sharedUse x"
  shows "privatelyHeld produce \<and> sharedUse produce"
  using assms by blast

lemma mercy_applies_to_passing_and_resident_strangers:
  fixes traveling residentNewcomer owedMercy :: "'p \<Rightarrow> bool"
    and guest :: "'p"
  assumes "traveling guest \<or> residentNewcomer guest"
    "\<forall> x. traveling x \<longrightarrow> owedMercy x"
    "\<forall> x. residentNewcomer x \<longrightarrow> owedMercy x"
  shows "owedMercy guest"
  using assms by blast

lemma household_instruction_includes_explanation_of_the_passover:
  fixes asksAboutRite callsForAccount teachesFaith :: "'a \<Rightarrow> bool"
    and occasion :: "'a"
  assumes "asksAboutRite occasion"
    "\<forall> x. asksAboutRite x \<longrightarrow> callsForAccount x"
    "\<forall> x. callsForAccount x \<longrightarrow> teachesFaith x"
  shows "teachesFaith occasion"
  using assms by blast

end
