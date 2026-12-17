theory Moral_Ceremonies
  imports Moral_Decalogue
begin

lemma worship_determines_the_reference_of_ceremonial_law:
  fixes specifiesWorship outwardObservance ceremonial :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "specifiesWorship p"
    "\<forall> x. specifiesWorship x \<longrightarrow> outwardObservance x"
    "\<forall> x. specifiesWorship x \<longrightarrow> outwardObservance x \<longrightarrow> ceremonial x"
  shows "ceremonial p"
  using assms by (rule ceremonial_precept_determines_worship)

lemma the_figure_changes_as_the_signified_event_is_fulfilled:
  fixes refersTo :: "'r \<Rightarrow> 't"
    and prediction commemoration :: "'r"
    and future past :: "'t"
  assumes "refersTo prediction = future"
    "refersTo commemoration = past"
    "future \<noteq> past"
  shows "prediction \<noteq> commemoration"
  using assms by metis

lemma one_mystery_can_call_for_multiple_figures:
  fixes depictedBenefit :: "'r \<Rightarrow> 'b"
    and riteA riteB :: "'r"
  assumes "depictedBenefit riteA \<noteq> depictedBenefit riteB"
  shows "riteA \<noteq> riteB"
  using assms by metis

lemma four_ceremonial_classes_follow_the_parts_of_worship:
  fixes offering instrument initiation conduct :: "'r \<Rightarrow> bool"
    and classified :: "'r \<Rightarrow> bool"
    and r :: "'r"
  assumes "offering r \<or> instrument r \<or> initiation r \<or> conduct r"
    "\<forall> x. offering x \<longrightarrow> classified x"
    "\<forall> x. instrument x \<longrightarrow> classified x"
    "\<forall> x. initiation x \<longrightarrow> classified x"
    "\<forall> x. conduct x \<longrightarrow> classified x"
  shows "classified r"
  using assms by blast

end
