theory Moral_Imputation
  imports Moral_Exterior
begin

lemma moral_evil_as_departure_from_rule:
  fixes voluntary evil departs disordered sinful :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "voluntary a"
    "evil a"
    "\<forall> x. voluntary x \<longrightarrow> evil x \<longrightarrow> departs x"
    "\<forall> x. departs x \<longrightarrow> disordered x"
    "\<forall> x. voluntary x \<longrightarrow> disordered x \<longrightarrow> sinful x"
  shows "sinful a"
  using assms by blast

lemma voluntary_mastery_and_blame:
  fixes voluntary controlled imputable evil blameworthy :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "voluntary a"
    "evil a"
    "\<forall> x. voluntary x \<longrightarrow> controlled x"
    "\<forall> x. controlled x \<longrightarrow> imputable x"
    "\<forall> x. imputable x \<longrightarrow> evil x \<longrightarrow> blameworthy x"
  shows "blameworthy a"
  using assms by blast

lemma injury_to_a_member_concerns_the_community:
  fixes member :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and injured owedRedress :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and injuredPerson community :: "'p"
    and deed :: "'a"
  assumes "injured deed injuredPerson"
    "member injuredPerson community"
    "\<forall> a p c. injured a p \<longrightarrow> member p c \<longrightarrow> injured a c"
    "\<forall> a p. injured a p \<longrightarrow> owedRedress a p"
  shows "owedRedress deed injuredPerson \<and> owedRedress deed community"
  using assms by blast

lemma divine_government_and_moral_recompense:
  fixes governs cares :: "'p \<Rightarrow> bool"
    and affectsCommon :: "'a \<Rightarrow> bool"
    and judges :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and god :: "'p"
    and act :: "'a"
  assumes "governs god"
    "\<forall> p. governs p \<longrightarrow> cares p"
    "affectsCommon act"
    "\<forall> p a. cares p \<longrightarrow> affectsCommon a \<longrightarrow> judges p a"
  shows "judges god act"
  using assms by blast

end
