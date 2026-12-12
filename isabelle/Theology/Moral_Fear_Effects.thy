theory Moral_Fear_Effects
  imports Moral_Fear_Causes
begin

lemma fear_contracts_through_perceived_weakness:
  fixes fears perceivesWeakness narrowed contracts :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "fears p"
    "\<forall> x. fears x \<longrightarrow> perceivesWeakness x"
    "\<forall> x. perceivesWeakness x \<longrightarrow> narrowed x"
    "\<forall> x. narrowed x \<longrightarrow> contracts x"
  shows "contracts p"
  using assms by blast

lemma seeking_counsel_and_judging_well:
  fixes fears regardsAsGrave seeksAdvice exaggerates judgesAccurately :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "fears p"
    "\<forall> x. fears x \<longrightarrow> regardsAsGrave x"
    "\<forall> x. regardsAsGrave x \<longrightarrow> seeksAdvice x"
    "exaggerates p"
    "\<forall> x. exaggerates x \<longrightarrow> \<not> judgesAccurately x"
  shows "seeksAdvice p \<and> \<not> judgesAccurately p"
  using assms by blast

lemma trembling_in_aquinas_physiology:
  fixes fear withdrawsHeat weakened trembles :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "fear p"
    "\<forall> x. fear x \<longrightarrow> withdrawsHeat x"
    "\<forall> x. withdrawsHeat x \<longrightarrow> weakened x"
    "\<forall> x. weakened x \<longrightarrow> trembles x"
  shows "trembles p"
  using assms by blast

lemma moderate_and_overwhelming_fear:
  fixes moderate extreme careful disoriented aided hindered :: "'p \<Rightarrow> bool"
    and x y :: "'p"
  assumes "moderate x"
    "extreme y"
    "\<forall> p. moderate p \<longrightarrow> careful p"
    "\<forall> p. careful p \<longrightarrow> aided p"
    "\<forall> p. extreme p \<longrightarrow> disoriented p"
    "\<forall> p. disoriented p \<longrightarrow> hindered p"
  shows "aided x \<and> hindered y"
  using assms by blast

end
