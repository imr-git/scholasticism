theory Moral_Force_Of_Law
  imports Moral_Human_Legislation
begin

lemma law_is_general_because_its_end_is_common:
  fixes commonEnd manyPersons manyActs continuing :: "'l \<Rightarrow> bool"
    and l :: "'l"
  assumes "commonEnd l"
    "\<forall> x. commonEnd x \<longrightarrow> manyPersons x \<and> manyActs x"
    "\<forall> x. commonEnd x \<longrightarrow> continuing x"
  shows "manyPersons l \<and> manyActs l \<and> continuing l"
  using assms by blast

lemma civil_prohibition_need_not_cover_every_vice:
  fixes vice withinPublicCapacity prohibited :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "vice a"
    "\<not> withinPublicCapacity a"
    "\<forall> x. prohibited x \<longrightarrow> withinPublicCapacity x"
  shows "\<not> (\<forall> x. vice x \<longrightarrow> prohibited x)"
  using assms by blast

lemma human_law_reaches_virtue_through_the_common_good:
  fixes directlyPublic supportsDiscipline relevantToLaw :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "directlyPublic a \<or> supportsDiscipline a"
    "\<forall> x. directlyPublic x \<longrightarrow> relevantToLaw x"
    "\<forall> x. supportsDiscipline x \<longrightarrow> relevantToLaw x"
  shows "relevantToLaw a"
  using assms by blast

lemma a_command_contrary_to_divine_good_cannot_bind_to_compliance:
  fixes contraryToDivine compatibleWithDivine boundToObey :: "'a \<Rightarrow> bool"
    and command :: "'a"
  assumes "contraryToDivine command"
    "\<forall> x. contraryToDivine x \<longrightarrow> \<not> compatibleWithDivine x"
    "\<forall> x. boundToObey x \<longrightarrow> compatibleWithDivine x"
  shows "\<not> boundToObey command"
  using assms by blast

lemma direction_by_law_and_coercion_by_law_differ:
  fixes followsWillingly directed coerced :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "followsWillingly a"
    "\<forall> x. followsWillingly x \<longrightarrow> directed x"
    "\<forall> x. coerced x \<longrightarrow> \<not> followsWillingly x"
  shows "directed a \<and> \<not> coerced a"
  using assms by blast

lemma urgent_exception_follows_the_purpose_of_the_common_rule:
  fixes literalHarms urgent cannotConsult exemptLiteral :: "'a \<Rightarrow> bool"
    and emergency :: "'a"
  assumes "literalHarms emergency"
    "urgent emergency"
    "\<forall> x. urgent x \<longrightarrow> cannotConsult x"
    "\<forall> x. literalHarms x \<longrightarrow> cannotConsult x \<longrightarrow> exemptLiteral x"
  shows "exemptLiteral emergency"
  using assms by blast

end
