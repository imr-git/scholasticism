theory Moral_Voluntary
  imports Moral_Acquisition
begin

lemma known_end_and_internal_origin:
  fixes human internal :: "'act \<Rightarrow> bool"
    and intended known :: "'act \<Rightarrow> 'g \<Rightarrow> bool"
    and a :: "'act"
  assumes "\<forall> x. human x \<longrightarrow> internal x"
    "\<forall> x. human x \<longrightarrow> (\<exists> g. intended x g)"
    "\<forall> x g. intended x g \<longrightarrow> known x g"
    "human a"
  shows "internal a \<and> (\<exists> g. intended a g \<and> known a g)"
  using assms by blast

lemma animal_voluntary_in_an_imperfect_sense:
  fixes animal internal sensesEnd knowsRatio rational :: "'act \<Rightarrow> bool"
    and a :: "'act"
  assumes "animal a"
    "\<forall> x. animal x \<longrightarrow> internal x \<and> sensesEnd x"
    "\<forall> x. knowsRatio x \<longrightarrow> rational x"
    "\<forall> x. animal x \<longrightarrow> \<not> rational x"
  shows "(internal a \<and> sensesEnd a) \<and> \<not> knowsRatio a"
  using assms by blast

lemma omission_imputable_without_positive_act:
  fixes canPrevent duty occursThroughOmission liable :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
    and positiveAct :: "'p \<Rightarrow> bool"
    and pilot :: "'p"
    and wreck :: "'e"
  assumes "canPrevent pilot wreck"
    "duty pilot wreck"
    "occursThroughOmission pilot wreck"
    "\<not> positiveAct pilot"
    "\<forall> p e. canPrevent p e \<longrightarrow> duty p e \<longrightarrow> occursThroughOmission p e \<longrightarrow> liable p e"
  shows "liable pilot wreck \<and> \<not> positiveAct pilot"
  using assms by blast

lemma elicited_willing_excludes_coercion:
  fixes elicited fromInclination violent :: "'act \<Rightarrow> bool"
    and a :: "'act"
  assumes "\<forall> x. elicited x \<longrightarrow> fromInclination x"
    "\<forall> x. violent x \<longrightarrow> \<not> fromInclination x"
    "elicited a"
  shows "\<not> violent a"
  using assms by blast

lemma violence_and_involuntariness:
  fixes forced opposingInclination knowing againstWill involuntary :: "'act \<Rightarrow> bool"
    and a :: "'act"
  assumes "\<forall> x. forced x \<longrightarrow> opposingInclination x"
    "\<forall> x. knowing x \<longrightarrow> opposingInclination x \<longrightarrow> againstWill x"
    "\<forall> x. againstWill x \<longrightarrow> involuntary x"
    "forced a"
    "knowing a"
  shows "involuntary a"
  using assms by blast

lemma fear_changes_the_circumstances_of_choice:
  fixes chooses refuses :: "'situation \<Rightarrow> 'act \<Rightarrow> bool"
    and storm calm :: "'situation"
    and throwCargo :: "'act"
  assumes "chooses storm throwCargo"
    "refuses calm throwCargo"
    "\<forall> s a. refuses s a \<longrightarrow> \<not> chooses s a"
  shows "chooses storm throwCargo \<and> \<not> chooses calm throwCargo \<and> storm \<noteq> calm"
  using assms by metis

lemma concupiscence_inclines_toward_the_object:
  fixes desired inclined againstWill involuntary :: "'act \<Rightarrow> bool"
    and a :: "'act"
  assumes "\<forall> x. desired x \<longrightarrow> inclined x"
    "\<forall> x. inclined x \<longrightarrow> \<not> againstWill x"
    "\<forall> x. involuntary x \<longrightarrow> againstWill x"
    "desired a"
  shows "\<not> involuntary a"
  using assms by blast

lemma antecedent_and_concomitant_ignorance:
  fixes omittedKnowledge wouldDoIfInformed voluntaryIgnorance againstWill :: "'act \<Rightarrow> bool"
    and antecedent concomitant :: "'act"
  assumes "omittedKnowledge antecedent"
    "\<not> voluntaryIgnorance antecedent"
    "\<not> wouldDoIfInformed antecedent"
    "wouldDoIfInformed concomitant"
    "\<forall> x. omittedKnowledge x \<longrightarrow> \<not> voluntaryIgnorance x \<longrightarrow> \<not> wouldDoIfInformed x \<longrightarrow> againstWill x"
    "\<forall> x. wouldDoIfInformed x \<longrightarrow> \<not> againstWill x"
  shows "againstWill antecedent \<and> \<not> againstWill concomitant"
  using assms by blast

end
