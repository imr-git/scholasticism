theory Moral_Original_Transmission
  imports Moral_Temptation
begin

lemma the_disorder_of_shared_nature_reaches_its_recipients:
  fixes receives :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
    and deprived :: "'n \<Rightarrow> bool"
    and inheritsDefect :: "'p \<Rightarrow> bool"
    and p :: "'p"
    and humanNature :: "'n"
  assumes "receives p humanNature"
    "deprived humanNature"
    "\<forall> x n. receives x n \<longrightarrow> deprived n \<longrightarrow> inheritsDefect x"
  shows "inheritsDefect p"
  using assms by blast

lemma a_fault_personal_to_a_parent_is_not_naturally_transmitted:
  fixes personalOnly affectsCommonNature transmissible :: "'a \<Rightarrow> bool"
    and laterFault :: "'a"
  assumes "personalOnly laterFault"
    "\<forall> x. personalOnly x \<longrightarrow> \<not> affectsCommonNature x"
    "\<forall> x. transmissible x \<longrightarrow> affectsCommonNature x"
  shows "\<not> transmissible laterFault"
  using assms by blast

lemma transmission_extends_to_the_domain_of_generation:
  fixes inGenerativeLine receivesNature inheritsDefect :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. inGenerativeLine p \<longrightarrow> receivesNature p"
    "\<forall> p. receivesNature p \<longrightarrow> inheritsDefect p"
  shows "\<forall> p. inGenerativeLine p \<longrightarrow> inheritsDefect p"
  using assms by blast

lemma material_derivation_alone_is_insufficient_for_transmission:
  fixes material activeLine contracts :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "material p"
    "\<not> activeLine p"
    "\<forall> x. contracts x \<longrightarrow> activeLine x"
  shows "material p \<and> \<not> contracts p"
  using assms by blast

lemma the_parental_counterfactual_depends_on_the_historical_generation_model:
  fixes paternalFault activeLineFromFallenParent contracts :: "'p \<Rightarrow> bool"
    and child :: "'p"
  assumes "\<not> paternalFault child"
    "\<forall> x. activeLineFromFallenParent x \<longrightarrow> paternalFault x"
    "\<forall> x. contracts x \<longrightarrow> activeLineFromFallenParent x"
  shows "\<not> contracts child"
  using assms by blast

end
