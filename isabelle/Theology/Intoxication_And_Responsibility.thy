theory Intoxication_And_Responsibility
  imports Sobriety_And_Reason
begin

lemma unforeseen_intoxication_can_diverge_from_a_culpable_choice:
  fixes intoxicated knowinglyOrNegligentlyCaused culpableOnThisGround :: "'a \<Rightarrow> bool"
    and event :: "'a"
  assumes "intoxicated event"
    "\<not> knowinglyOrNegligentlyCaused event"
    "\<forall> a. culpableOnThisGround a \<longrightarrow> knowinglyOrNegligentlyCaused a"
  shows "\<exists> a. intoxicated a \<and> \<not> culpableOnThisGround a"
  using assms by blast

lemma choosing_known_impairment_has_a_different_moral_description_from_unforeseen_loss:
  fixes knowinglyPrefersImpairment voluntarilyDisablesReason graveByChoice :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "knowinglyPrefersImpairment act"
    "\<forall> a. knowinglyPrefersImpairment a \<longrightarrow> voluntarilyDisablesReason a"
    "\<forall> a. voluntarilyDisablesReason a \<longrightarrow> graveByChoice a"
  shows "graveByChoice act"
  using assms by blast

lemma the_good_deprived_supplies_the_principle_of_comparison:
  fixes deprivesGreaterGood graverByObject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and divineOffense drunkenness :: "'a"
  assumes "deprivesGreaterGood divineOffense drunkenness"
    "\<forall> a c. deprivesGreaterGood a c \<longrightarrow> graverByObject a c"
  shows "graverByObject divineOffense drunkenness"
  using assms by blast

lemma present_impairment_does_not_alone_settle_responsibility_for_its_consequences:
  fixes presentlyImpaired antecedentlyCulpable :: "'a \<Rightarrow> bool"
    and unforeseen chosen :: "'a"
  assumes "presentlyImpaired unforeseen \<and> presentlyImpaired chosen"
    "\<not> antecedentlyCulpable unforeseen \<and> antecedentlyCulpable chosen"
  shows "(\<exists> a. presentlyImpaired a \<and> \<not> antecedentlyCulpable a) \<and> (\<exists> a. presentlyImpaired a \<and> antecedentlyCulpable a)"
  using assms by blast

end
