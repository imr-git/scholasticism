theory Foundations07
  imports Main
begin

text \<open>DM 7.1, paragraphs 4–5, 16–20. Suárez allows a particular quantity to exist after it ceases to
  belong to its subject. The quantity and its being borne by that subject must then differ. Yet this
  way of belonging cannot itself exist independently of a bearer. The example gives a distinction
  weaker than mutual independence.\<close>
lemma a_mode_is_distinct_from_its_bearer:
  fixes quantity inherence :: "'a"
    and persists existsInItsOwnRight mode :: "'a \<Rightarrow> bool"
  assumes premise_separation: "persists quantity \<and> \<not> persists inherence"
      and premise_asMode: "mode inherence"
      and premise_dependence: "(\<forall>m. mode m \<longrightarrow> \<not> existsInItsOwnRight m)"
  shows "inherence \<noteq> quantity \<and> \<not> existsInItsOwnRight inherence"
  using assms by blast

text \<open>DM 7.2, paragraphs 2–3, 6–10, 24–28. A circumstance where one item exists without another
  establishes their nonidentity. If each can exist without the other under direct divine
  conservation, the case for treating them as distinct things is stronger. One-way separation allows
  essential dependence in the other direction.\<close>
lemma signs_of_distinction:
  fixes bearer mode :: "'a"
    and occurs :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
    and alone :: "'b"
  assumes premise_oneWay: "occurs bearer alone \<and> \<not> occurs mode alone"
      and premise_essentialDependence: "(\<forall>w. occurs mode w \<longrightarrow> occurs bearer w)"
  shows "bearer \<noteq> mode \<and> \<not> ((\<exists>w. occurs mode w \<and> \<not> occurs bearer w))"
  using assms by blast

text \<open>DM 7.2, paragraphs 6–10, 24–26. Suppose each of two items can be sustained directly in circumstances
  where the other is absent. If one were essentially a way the other exists, it would require that
  bearer in every such circumstance. Mutual separation rules out both directions of that dependence
  while allowing dependence on a third thing.\<close>
lemma mutual_separation_excludes_modal_dependence:
  fixes a b :: "'a"
    and occurs :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
    and isDependentModeOf :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_conservation: "((\<exists>w. occurs a w \<and> \<not> occurs b w)) \<and> ((\<exists>w. occurs b w \<and> \<not> occurs a w))"
      and premise_dependence: "(\<forall>m t w. isDependentModeOf m t \<longrightarrow> occurs m w \<longrightarrow> occurs t w)"
  shows "a \<noteq> b \<and> \<not> isDependentModeOf a b \<and> \<not> isDependentModeOf b a"
  using assms by metis

text \<open>DM 7.3, paragraphs 2–8. If two finite subjects are each the same as a third in a fixed respect, they
  are the same as each other in that respect. Other conceptual differences can remain. Suárez
  qualifies the theological application because divine persons can share an essence while standing
  in opposed relations.\<close>
lemma identity_in_the_same_respect:
  fixes a b c :: "'a"
    and valueInRespect :: "'a \<Rightarrow> 'b"
  assumes premise_firstIdentity: "valueInRespect a = valueInRespect c"
      and premise_secondIdentity: "valueInRespect b = valueInRespect c"
  shows "valueInRespect a = valueInRespect b"
  using assms by metis

end
