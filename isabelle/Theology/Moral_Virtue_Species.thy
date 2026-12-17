theory Moral_Virtue_Species
  imports Moral_Virtue_Passion
begin

lemma different_relations_to_reason_specify_habits:
  fixes relation :: "'h \<Rightarrow> 'r"
    and species :: "'h \<Rightarrow> 's"
    and a b :: "'h"
  assumes "relation a \<noteq> relation b"
    "\<forall> x y. species x = species y \<longrightarrow> relation x = relation y"
  shows "species a \<noteq> species b"
  using assms by blast

lemma external_due_and_interior_measure_can_both_fail:
  fixes violatesDue excessiveAnger unjust violatesMeekness :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "violatesDue a"
    "excessiveAnger a"
    "\<forall> x. violatesDue x \<longrightarrow> unjust x"
    "\<forall> x. excessiveAnger x \<longrightarrow> violatesMeekness x"
  shows "unjust a \<and> violatesMeekness a"
  using assms by blast

lemma a_common_due_admits_distinct_titles:
  fixes rendersDue :: "'h \<Rightarrow> bool"
    and title :: "'h \<Rightarrow> 'd"
    and piety gratitude :: "'h"
  assumes "rendersDue piety"
    "rendersDue gratitude"
    "title piety \<noteq> title gratitude"
  shows "rendersDue piety \<and> rendersDue gratitude \<and> piety \<noteq> gratitude"
  using assms by metis

lemma opposite_passions_can_share_one_virtue:
  fixes measureOf :: "'p \<Rightarrow> 'm"
    and governing :: "'m \<Rightarrow> 'v"
    and fear daring :: "'p"
  assumes "fear \<noteq> daring"
    "measureOf fear = measureOf daring"
  shows "fear \<noteq> daring \<and> governing (measureOf fear) = governing (measureOf daring)"
  using assms by metis

lemma one_kind_of_passion_can_fall_under_several_virtues:
  fixes passionKind :: "'o \<Rightarrow> 'p"
    and rationalRelation :: "'o \<Rightarrow> 'r"
    and virtueKind :: "'o \<Rightarrow> 'v"
    and x y :: "'o"
  assumes "passionKind x = passionKind y"
    "rationalRelation x \<noteq> rationalRelation y"
    "\<forall> a b. virtueKind a = virtueKind b \<longrightarrow> rationalRelation a = rationalRelation b"
  shows "passionKind x = passionKind y \<and> virtueKind x \<noteq> virtueKind y"
  using assms by blast

end
