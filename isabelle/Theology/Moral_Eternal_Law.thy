theory Moral_Eternal_Law
  imports Moral_Effects_Of_Law
begin

lemma divine_wisdom_is_law_insofar_as_it_directs:
  fixes exemplar directs hasCharacterOfLaw :: "'r \<Rightarrow> bool"
    and wisdom :: "'r"
  assumes "exemplar wisdom"
    "directs wisdom"
    "\<forall> x. directs x \<longrightarrow> hasCharacterOfLaw x"
  shows "exemplar wisdom \<and> hasCharacterOfLaw wisdom"
  using assms by blast

lemma knowing_common_truths_gives_indirect_knowledge_of_eternal_law:
  fixes knowsPrinciples participates knowsByEffect :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "knowsPrinciples a"
    "\<forall> x. knowsPrinciples x \<longrightarrow> participates x"
    "\<forall> x. participates x \<longrightarrow> knowsByEffect x"
  shows "knowsByEffect a"
  using assms by blast

lemma right_laws_of_subordinate_rulers_derive_from_the_highest_rule:
  fixes rightRule participates derivesFromHighest :: "'l \<Rightarrow> bool"
    and l :: "'l"
  assumes "rightRule l"
    "\<forall> x. rightRule x \<longrightarrow> participates x"
    "\<forall> x. participates x \<longrightarrow> derivesFromHighest x"
  shows "derivesFromHighest l"
  using assms by blast

lemma created_necessity_does_not_exempt_a_thing_from_eternal_law:
  fixes necessary created governed underLaw :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "necessary a \<and> created a"
    "\<forall> x. created x \<longrightarrow> governed x"
    "\<forall> x. governed x \<longrightarrow> underLaw x"
  shows "necessary a \<and> underLaw a"
  using assms by blast

lemma natural_inclination_orders_an_irrational_creature_without_recognition:
  fixes impressed directed understandsPrecept :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "impressed a"
    "\<forall> x. impressed x \<longrightarrow> directed x"
    "\<not> understandsPrecept a"
  shows "directed a \<and> \<not> understandsPrecept a"
  using assms by blast

lemma failure_of_obedience_leaves_subjection_by_consequence:
  fixes disobeys undergoesOrder subjectToOrder :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "disobeys a"
    "\<forall> x. disobeys x \<longrightarrow> undergoesOrder x"
    "\<forall> x. undergoesOrder x \<longrightarrow> subjectToOrder x"
  shows "subjectToOrder a"
  using assms by blast

end
