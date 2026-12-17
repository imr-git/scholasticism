theory Moral_Sin_Causes
  imports Moral_Sin_Subject
begin

lemma a_positive_act_and_its_disorder_have_different_causal_accounts:
  fixes chosenGood guidanceMissing positiveAct disordered intendsDisorder :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "chosenGood a"
    "guidanceMissing a"
    "\<not> intendsDisorder a"
    "\<forall> x. chosenGood x \<longrightarrow> positiveAct x"
    "\<forall> x. positiveAct x \<longrightarrow> guidanceMissing x \<longrightarrow> disordered x"
  shows "positiveAct a \<and> disordered a \<and> \<not> intendsDisorder a"
  using assms by blast

lemma an_apparent_good_needs_voluntary_completion:
  fixes apparentGood lacksRule elects attraction sin :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "apparentGood a"
    "lacksRule a"
    "elects a"
    "\<forall> x. apparentGood x \<longrightarrow> attraction x"
    "\<forall> x. attraction x \<longrightarrow> lacksRule x \<longrightarrow> elects x \<longrightarrow> sin x"
  shows "sin a"
  using assms by blast

lemma external_suggestion_is_insufficient_without_consent:
  fixes suggested consent sin :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "suggested a"
    "\<not> consent a"
    "\<forall> x. sin x \<longrightarrow> consent x"
  shows "\<not> (\<forall> x. suggested x \<longrightarrow> sin x)"
  using assms by blast

lemma one_fault_can_give_another_its_end:
  fixes seeks :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and chosenFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and takesEnd :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and simony ambition :: "'a"
    and distinction :: "'g"
  assumes "seeks ambition distinction"
    "chosenFor simony ambition"
    "\<forall> x y g. chosenFor x y \<longrightarrow> seeks y g \<longrightarrow> takesEnd x g"
  shows "takesEnd simony distinction"
  using assms by blast

end
