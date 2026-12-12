theory Foundations04
  imports Main
begin

text \<open>DM 4.1, paragraphs 6–13, 15–19, 24–26. Adding a positive entity to make a thing one raises the same
  question about the entity just added. Suárez explains unity by a thing’s lack of internal
  division. Different things can each satisfy that condition even if the things themselves differ in
  perfection.\<close>
lemma unity_adds_indivision:
  fixes being divided one :: "'a \<Rightarrow> bool"
    and x y :: "'a"
  assumes premise_unit: "(\<forall>t. one t \<longleftrightarrow> being t \<and> \<not> divided t)"
      and premise_individuals: "being x \<and> being y"
      and premise_undivided: "\<not> divided x \<and> \<not> divided y"
      and premise_distinct: "x \<noteq> y"
  shows "one x \<and> one y \<and> x \<noteq> y"
  using assms by blast

lemma bare_indivision_fails_with_real_bearers:
  fixes being divided one :: "'a \<Rightarrow> bool"
  assumes real_bearer: "one absent \<longrightarrow> being absent"
      and empty_case: "\<not> being absent \<and> \<not> divided absent"
  shows "\<not> (\<forall>x. one x \<longleftrightarrow> \<not> divided x)"
  using assms by blast

lemma unity_bearer_does_not_entail_indivision:
  "\<exists>being divided one :: bool option \<Rightarrow> bool.
    (\<forall>x. being x \<and> \<not> divided x \<longrightarrow> one x) \<and>
    (\<forall>x. one x \<longrightarrow> being x) \<and>
    (\<exists>x. \<not> being x \<and> \<not> divided x) \<and>
    (\<exists>x. being x \<and> \<not> divided x \<and> one x) \<and>
    (\<exists>x. one x \<and> divided x)"
proof -
  let ?present = "\<lambda>x :: bool option. x \<noteq> None"
  let ?divided = "\<lambda>x :: bool option. x = Some True"
  have absent: "\<not> ?present None \<and> \<not> ?divided None" by simp
  have undivided: "?present (Some False) \<and> \<not> ?divided (Some False)" by simp
  have divided: "?present (Some True) \<and> ?divided (Some True)" by simp
  show ?thesis
    apply (rule exI[where x="?present"])
    apply (rule exI[where x="?divided"])
    apply (rule exI[where x="?present"])
    using absent undivided divided by blast
qed

text \<open>DM 4.2, paragraphs 6–10. To call something one is to say both that there is a real basis for the
  attribution and that it is undivided in the relevant respect. A bare negative description could
  also apply where there is nothing. The abstract noun “unity” retains the commitment to a real
  basis.\<close>
lemma one_signifies_undivided_being:
  fixes being divided one :: "'a \<Rightarrow> bool"
    and emptyCaseObject :: "'a"
  assumes premise_account: "(\<forall>x. one x \<longleftrightarrow> being x \<and> \<not> divided x)"
      and premise_emptyCase: "\<not> being emptyCaseObject \<and> \<not> divided emptyCaseObject"
  shows "\<not> ((\<forall>x. one x \<longleftrightarrow> \<not> divided x))"
  apply (rule bare_indivision_fails_with_real_bearers[where being=being and absent=emptyCaseObject])
  using premise_account premise_emptyCase by blast+

text \<open>DM 4.3, paragraphs 3–6, 10, 13–16. When parts have the connection required for a whole of their
  kind, a composite can count as one thing. Merely arranging several things for a common purpose
  gives a weaker sense in which they count as one.\<close>
lemma intrinsic_and_accidental_unity:
  fixes whole heap :: "'a"
    and intrinsicallyComplete unified oneInItsOwnRight unifiedByArrangement :: "'a \<Rightarrow> bool"
  assumes premise_criterion: "(\<forall>x. oneInItsOwnRight x \<longleftrightarrow> intrinsicallyComplete x \<and> unified x)"
      and premise_composite: "intrinsicallyComplete whole \<and> unified whole"
      and premise_collection: "unifiedByArrangement heap \<and> \<not> unified heap"
  shows "oneInItsOwnRight whole \<and> \<not> oneInItsOwnRight heap"
  using assms by blast

text \<open>DM 4.4, paragraphs 3–6. Each thing capable of existence in its own right counts as one insofar as it
  is undivided. A continuous whole can admit division while remaining actually undivided. Once
  divided, a collection can still count as one under a description that groups its members.\<close>
lemma convertibility_of_unity:
  fixes being divided one manyInPotency :: "'a \<Rightarrow> bool"
    and continuum :: "'a"
  assumes premise_beingUndivided: "(\<forall>x. being x \<longrightarrow> \<not> divided x)"
      and premise_definitionOfOne: "(\<forall>x. one x \<longleftrightarrow> being x \<and> \<not> divided x)"
      and premise_continuity: "being continuum \<and> manyInPotency continuum"
  shows "((\<forall>x. being x \<longleftrightarrow> one x)) \<and> (one continuum \<and> manyInPotency continuum)"
  using assms by blast

text \<open>DM 4.5, paragraphs 2–7. A heap and a genuinely unified whole count as one in different senses. There
  is a further issue about God and created things. If calling them one had exactly the same meaning
  in each case, the positive component of unity, being, would also have to apply in the same sense.
  A shared negation of division alone leaves this open.\<close>
lemma analogy_of_one:
  fixes god creature :: "'a"
    and sameSenseOfOne sameSenseOfBeing commonNegation :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_foundation: "(\<forall>x y. sameSenseOfOne x y \<longrightarrow> sameSenseOfBeing x y)"
      and premise_analogy: "\<not> sameSenseOfBeing god creature"
      and premise_negationShared: "commonNegation god creature"
  shows "commonNegation god creature \<and> \<not> sameSenseOfOne god creature"
  using assms by blast

text \<open>DM 4.6, paragraphs 1–4. A plurality consists of units. Describing the members as many treats them as
  actually divided. Describing something as one excludes division within it in the relevant respect.
  The same units can also provide a measure for counting the plurality.\<close>
lemma opposition_of_one_and_many:
  fixes one many divided :: "'a \<Rightarrow> bool"
    and constituent :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_indivision: "(\<forall>x. one x \<longrightarrow> \<not> divided x)"
      and premise_division: "(\<forall>x. many x \<longrightarrow> divided x)"
      and premise_units: "(\<forall>x. many x \<longrightarrow> (\<exists>y. constituent y x \<and> one y))"
  shows "(\<forall>x. many x \<longrightarrow> \<not> one x \<and> ((\<exists>y. constituent y x \<and> one y)))"
  using assms by blast

text \<open>DM 4.7, paragraphs 1–4. A plurality requires units, so units have priority in the order of being. To
  understand what “undivided” means we must grasp division, so the order in which we grasp the
  concepts can run the other way.\<close>
lemma priority_of_unity:
  fixes unity plurality division indivision :: "'a"
    and presupposesInThings presupposesInThought ontologicallyPrior priorInUnderstanding :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_unitsFirst: "presupposesInThings plurality unity"
      and premise_negationAfter: "presupposesInThought indivision division"
      and premise_realOrder: "(\<forall>x y. presupposesInThings x y \<longrightarrow> ontologicallyPrior y x)"
      and premise_cognitiveOrder: "(\<forall>x y. presupposesInThought x y \<longrightarrow> priorInUnderstanding y x)"
  shows "ontologicallyPrior unity plurality \<and> priorInUnderstanding division indivision"
  using assms by blast

text \<open>DM 4.8, paragraphs 5–10. On Suárez’s stated readings, finite or infinite and one or many each
  classify everything under consideration. Finitude and infinity come first when the question
  concerns degrees of essential perfection. One and many come first when the question concerns
  unity.\<close>
lemma priority_among_divisions:
  fixes being finiteOrInfinite oneOrMany :: "'a \<Rightarrow> bool"
    and essentialDivision unityDivision beingAspect unityAspect :: "'a"
    and directlyDetermines firstRelativeTo :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_essentialScope: "(\<forall>x. finiteOrInfinite x \<longleftrightarrow> being x)"
      and premise_unityScope: "(\<forall>x. oneOrMany x \<longleftrightarrow> being x)"
      and premise_respects: "directlyDetermines essentialDivision beingAspect \<and> directlyDetermines unityDivision unityAspect"
      and premise_formality: "(\<forall>x y. directlyDetermines x y \<longrightarrow> firstRelativeTo x y)"
  shows "((\<forall>x. finiteOrInfinite x \<longleftrightarrow> oneOrMany x)) \<and> firstRelativeTo essentialDivision beingAspect \<and> firstRelativeTo unityDivision unityAspect"
  using assms by blast

text \<open>DM 4.8, paragraphs 4–7. Restrict attention to what can exist in its own right. Finite and infinite
  exhaust grades of essential perfection. Simple and composite exhaust a second division when “many”
  includes potential parts. The divisions can thus cover precisely the same domain while answering
  different questions.\<close>
lemma equal_extent_from_exhaustive_alternatives:
  fixes realBeing finite composite :: "'a \<Rightarrow> bool"
  shows "(\<forall>x. ((realBeing x \<and> finite x) \<or> (realBeing x \<and> \<not> finite x)) \<longleftrightarrow> ((realBeing x \<and> \<not> composite x) \<or> (realBeing x \<and> composite x)))"
  by blast

text \<open>DM 4.9, paragraphs 8–14. A body counts as quantitatively one in virtue of its quantity. That
  particular quantity can itself count as one, and an immaterial thing can be undivided. Unity
  therefore applies more broadly than being quantitatively one.\<close>
lemma transcendental_and_quantitative_unity:
  fixes spirit :: "'a"
    and realBeing divided one quantitative material :: "'a \<Rightarrow> bool"
  assumes premise_immaterialCase: "realBeing spirit \<and> \<not> divided spirit \<and> \<not> material spirit"
      and premise_transcendental: "(\<forall>x. realBeing x \<longrightarrow> \<not> divided x \<longrightarrow> one x)"
      and premise_quantityRequiresBody: "(\<forall>x. quantitative x \<longrightarrow> material x)"
  shows "(\<exists>x. one x \<and> \<not> quantitative x)"
  using assms by blast

text \<open>DM 4.9, paragraphs 12–14. Sameness of kind and numerical unity answer different questions. Several
  numerically distinct individuals can satisfy one undivided account of their kind. Applying the
  idea of unity to both requires specifying the respect in which division is at issue.\<close>
lemma unity_at_different_levels:
  fixes species individual :: "'a"
    and formal numeric :: "'b"
    and realUnder dividedUnder undividedEntityInRespect :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
  assumes premise_accounts: "(\<forall>x r. undividedEntityInRespect x r \<longleftrightarrow> realUnder x r \<and> \<not> dividedUnder x r)"
      and premise_formalUnity: "realUnder species formal \<and> \<not> dividedUnder species formal"
      and premise_instancesSeveral: "dividedUnder species numeric"
      and premise_individualUnity: "realUnder individual numeric \<and> \<not> dividedUnder individual numeric"
  shows "undividedEntityInRespect species formal \<and> \<not> undividedEntityInRespect species numeric \<and> undividedEntityInRespect individual numeric"
  using assms by blast

end
