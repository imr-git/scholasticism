theory Aquinas_Knowledge
  imports Aquinas_Names
begin

lemma immateriality_and_cognitive_reach:
  fixes god :: "'e"
    and knows :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and atLeastAsImmaterial :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> x. atLeastAsImmaterial god x)"
      "(\<forall> a b f. atLeastAsImmaterial a b \<longrightarrow> knows b f \<longrightarrow> knows a f)"
  shows "(\<forall> x f. knows x f \<longrightarrow> knows god f)"
  using assms by blast

lemma self_understanding_through_its_own_form:
  fixes god :: "'e"
    and intellect species :: "'f"
    and intellectuallyPresent :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and understandsThrough :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "intellectuallyPresent species god"
      "species = intellect"
      "(\<forall> x f. intellectuallyPresent f x \<longrightarrow> understandsThrough x f)"
  shows "intellectuallyPresent intellect god \<and> understandsThrough god intellect"
  using assms by blast

lemma self_comprehension_through_equal_actuality:
  fixes god :: "'e"
    and cognitivePower actuality intelligibility :: "'e \<Rightarrow> 'f"
  assumes "cognitivePower god = actuality god"
      "intelligibility god = actuality god"
  shows "cognitivePower god = intelligibility god"
  using assms by simp

lemma the_divine_act_of_understanding_is_substance:
  fixes intellectAct substance :: "'e"
    and potentialTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "intellectAct \<noteq> substance \<longrightarrow> potentialTo substance intellectAct"
      "(\<forall> f. \<not> potentialTo substance f)"
  shows "intellectAct = substance"
  using assms by blast

lemma knowledge_of_power_includes_its_effects:
  fixes god :: "'e"
    and perfectlyKnown powerKnown :: "'e \<Rightarrow> bool"
    and effectOf knownIn :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "perfectlyKnown god"
      "(\<forall> x. perfectlyKnown x \<longrightarrow> powerKnown x)"
      "(\<forall> a x. powerKnown a \<longrightarrow> effectOf x a \<longrightarrow> knownIn x a)"
  shows "(\<forall> x. effectOf x god \<longrightarrow> knownIn x god)"
  using assms by blast

lemma proper_knowledge_of_particular_modes:
  fixes creature :: "'e \<Rightarrow> bool"
    and mode :: "'e \<Rightarrow> 'f"
    and attainable knownMode :: "'f \<Rightarrow> bool"
    and knowsDistinctly :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. creature x \<longrightarrow> attainable (mode x))"
      "(\<forall> m. attainable m \<longrightarrow> knownMode m)"
      "(\<forall> x. knownMode (mode x) \<longrightarrow> knowsDistinctly x)"
  shows "(\<forall> x. creature x \<longrightarrow> knowsDistinctly x)"
  using assms by blast

lemma immediate_knowledge_excludes_discourse:
  fixes effect knownInCause previouslyUnknown :: "'e \<Rightarrow> bool"
    and inferred :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. effect x \<longrightarrow> knownInCause x)"
      "(\<forall> x. knownInCause x \<longrightarrow> \<not> previouslyUnknown x)"
      "(\<forall> x. inferred x \<longrightarrow> previouslyUnknown x)"
  shows "(\<forall> x. effect x \<longrightarrow> \<not> inferred x)"
  using assms by blast

lemma productive_knowledge_requires_determination_by_will:
  fixes effect :: "'e \<Rightarrow> bool"
    and plan :: "'e \<Rightarrow> 'f"
    and produces chosen :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and knownForm :: "'f \<Rightarrow> bool"
  assumes "(\<forall> x. effect x \<longrightarrow> knownForm (plan x))"
      "(\<forall> x. effect x \<longrightarrow> chosen (plan x) x)"
      "(\<forall> f x. knownForm f \<longrightarrow> chosen f x \<longrightarrow> produces f x)"
  shows "(\<forall> x. effect x \<longrightarrow> (\<exists> f. knownForm f \<and> chosen f x \<and> produces f x))"
  using assms by blast

lemma vision_and_simple_intelligence:
  fixes actualAt :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and possible seen conceived :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x t. actualAt x t \<longrightarrow> seen x)"
      "(\<forall> x. possible x \<longrightarrow> conceived x)"
      "(\<forall> x. seen x \<longrightarrow> (\<exists> t. actualAt x t))"
  shows "((\<forall> x t. actualAt x t \<longrightarrow> seen x)) \<and> ((\<forall> x. possible x \<longrightarrow> ((\<forall> t. \<not> actualAt x t)) \<longrightarrow> conceived x \<and> \<not> seen x))"
  using assms by blast

lemma evil_known_as_a_privation:
  fixes privationOf knownThrough :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and goodKnown :: "'f \<Rightarrow> bool"
    and evil :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. evil x \<longrightarrow> (\<exists> g. goodKnown g \<and> privationOf x g))"
      "(\<forall> x g. goodKnown g \<longrightarrow> privationOf x g \<longrightarrow> knownThrough x g)"
  shows "(\<forall> x. evil x \<longrightarrow> (\<exists> g. goodKnown g \<and> knownThrough x g))"
  using assms by blast

lemma knowledge_of_singulars_through_individuating_principles:
  fixes singular :: "'e \<Rightarrow> bool"
    and matter form :: "'e \<Rightarrow> 'f"
    and produces knows :: "'f \<Rightarrow> bool"
    and knowsIndividual :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. singular x \<longrightarrow> produces (matter x) \<and> produces (form x))"
      "(\<forall> f. produces f \<longrightarrow> knows f)"
      "(\<forall> x. knows (matter x) \<longrightarrow> knows (form x) \<longrightarrow> knowsIndividual x)"
  shows "(\<forall> x. singular x \<longrightarrow> knowsIndividual x)"
  using assms by blast

lemma no_finite_bound_to_distinct_known_possibles:
  fixes itemAt :: "nat \<Rightarrow> 'e"
    and possible known :: "'e \<Rightarrow> bool"
  assumes "(\<forall> n. possible (itemAt n))"
      "(\<forall> x. possible x \<longrightarrow> known x)"
      "(\<forall> n m. n < m \<longrightarrow> itemAt n \<noteq> itemAt m)"
  shows "(\<forall> n. (\<exists> m. n < m \<and> known (itemAt m) \<and> itemAt n \<noteq> itemAt m))"
  using assms by (auto intro!: exI[where x="_ + 1"])

lemma future_contingent_known_in_its_presence:
  fixes actualAt eternallyPresent knownAsPresent :: "'e \<Rightarrow> 't \<Rightarrow> bool"
    and contingentInCause :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x t. actualAt x t \<longrightarrow> eternallyPresent x t)"
      "(\<forall> x t. eternallyPresent x t \<longrightarrow> knownAsPresent x t)"
  shows "(\<forall> x t. contingentInCause x \<longrightarrow> actualAt x t \<longrightarrow> contingentInCause x \<and> knownAsPresent x t)"
  using assms by blast

lemma knowledge_of_all_formable_propositions:
  fixes possibleStatement :: "'e \<Rightarrow> bool"
    and canForm :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and inCreaturePower known :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. possibleStatement p \<longrightarrow> (\<exists> a. canForm a p))"
      "(\<forall> a p. canForm a p \<longrightarrow> inCreaturePower p)"
      "(\<forall> p. inCreaturePower p \<longrightarrow> known p)"
  shows "(\<forall> p. possibleStatement p \<longrightarrow> known p)"
  using assms by blast

lemma immutability_of_divine_knowledge:
  fixes knowledge essence :: "'e"
    and varies :: "'e \<Rightarrow> bool"
  assumes "knowledge = essence"
      "\<not> varies essence"
  shows "\<not> varies knowledge"
  using assms by blast

lemma practical_knowledge_depends_on_a_productive_end:
  fixes producible produced practicalAsToEnd purelySpeculative :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. practicalAsToEnd x \<longleftrightarrow> produced x)"
      "(\<forall> x. \<not> producible x \<longrightarrow> purelySpeculative x)"
      "(\<forall> x. produced x \<longrightarrow> producible x)"
  shows "((\<forall> x. producible x \<longrightarrow> \<not> produced x \<longrightarrow> \<not> practicalAsToEnd x)) \<and> ((\<forall> x. \<not> producible x \<longrightarrow> purelySpeculative x \<and> \<not> practicalAsToEnd x))"
  using assms by blast

end
