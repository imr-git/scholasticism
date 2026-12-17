theory Foundations02
  imports Main
begin

text \<open>DM 2.1, paragraphs 1, 8–13. In one act of thought a person can consider both a substance and a
  particular feature simply as things that are. Such an act leaves their distinguishing
  characteristics open. Several thinkers, or one thinker on different occasions, can have distinct
  tokens of this kind of thought.\<close>
lemma one_formal_concept:
  fixes act :: "'a"
    and substance accident :: "'b"
    and conceivesAsBeing :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
    and thoughtOfOnlyOneCategory :: "'a \<Rightarrow> bool"
  assumes premise_commonAct: "conceivesAsBeing act substance \<and> conceivesAsBeing act accident"
      and premise_particularOnly: "(\<forall>a. thoughtOfOnlyOneCategory a \<longrightarrow> \<not> (conceivesAsBeing a substance \<and> conceivesAsBeing a accident))"
  shows "(\<exists>a. conceivesAsBeing a substance \<and> conceivesAsBeing a accident \<and> \<not> thoughtOfOnlyOneCategory a)"
  using assms by blast

text \<open>DM 2.1, paragraphs 9–12. Two acts of thought can be of the same type when they present the same
  aspect of their objects in the same way. The number of things that fall under the concept
  therefore need not determine the number of types of thought.\<close>
lemma unity_of_act_under_its_immediate_object:
  fixes actOfBeing :: "'a"
    and aspectOf typeOfAct :: "'a \<Rightarrow> 'b"
    and beingAspect :: "'b"
    and sameMode :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_paradigm: "aspectOf actOfBeing = beingAspect"
      and premise_specification: "(\<forall>a b. sameMode a b \<longrightarrow> aspectOf a = aspectOf b \<longrightarrow> typeOfAct a = typeOfAct b)"
  shows "(\<exists>k. (\<forall>a. sameMode a actOfBeing \<longrightarrow> aspectOf a = beingAspect \<longrightarrow> typeOfAct a = k))"
  using assms by metis

text \<open>DM 2.2, paragraphs 8–9, 14–16, 20–22, 33–35. Suppose all things capable of existence have something
  in common. If a thinker can select that shared aspect as the content of a concept, one concept
  applies across categories. Its application to a substance and to a dependent feature can differ in
  character. The argument leaves open whether they share a genus.\<close>
lemma unity_of_objective_concept:
  fixes beingAspect :: "'b"
    and realBeing :: "'a \<Rightarrow> bool"
    and agreesIn fallsUnder :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
  assumes premise_commonRespect: "(\<forall>x. realBeing x \<longrightarrow> agreesIn x beingAspect)"
      and premise_abstraction: "(\<forall>a. ((\<forall>x. realBeing x \<longrightarrow> agreesIn x a)) \<longrightarrow> ((\<forall>x. realBeing x \<longrightarrow> fallsUnder x a)))"
  shows "(\<exists>a. (\<forall>x. realBeing x \<longrightarrow> fallsUnder x a))"
  using assms by blast

text \<open>DM 2.2, paragraphs 8–10, 14–15, 21–22. A thinker can consider a substance as a being without taking
  it to be a feature. That rules out a conjunctive analysis requiring both. An explicitly
  disjunctive thought would present the alternatives, yet the thinker need not consider either
  distinguishing characteristic. Coextension alone does not settle which content the thinker grasps.\<close>
lemma immediate_object_is_prior_to_categorial_division:
  fixes act :: "'c"
    and substance :: "'a"
    and immediateObject :: "'c \<Rightarrow> 'b"
    and substanceAspect featureAspect :: "'b"
    and fallsUnder :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
    and explicitlyConsiders :: "'c \<Rightarrow> 'b \<Rightarrow> bool"
    and hasConjunctiveContent explicitDisjunction :: "'b \<Rightarrow> bool"
    and isParticularFeature :: "'a \<Rightarrow> bool"
  assumes premise_representation: "fallsUnder substance (immediateObject act)"
      and premise_categoricalExclusion: "\<not> isParticularFeature substance"
      and premise_conjunctiveContent: "(\<forall>conceptualContent. hasConjunctiveContent conceptualContent \<longrightarrow> (\<forall>x. fallsUnder x conceptualContent \<longrightarrow> isParticularFeature x))"
      and premise_disjunctiveContent: "(\<forall>a. explicitDisjunction (immediateObject a) \<longrightarrow> explicitlyConsiders a substanceAspect \<and> explicitlyConsiders a featureAspect)"
      and premise_precision: "\<not> explicitlyConsiders act featureAspect"
  shows "(\<exists>conceptualContent. conceptualContent = immediateObject act \<and> fallsUnder substance conceptualContent \<and> \<not> hasConjunctiveContent conceptualContent \<and> \<not> explicitDisjunction conceptualContent)"
  using assms by metis

text \<open>DM 2.2, paragraphs 29–31. Suppose that every substance were material. Suárez takes seriously the
  suggestion that metaphysics would still be needed. His preferred reply assigns the study of all
  natures and their common features to physics on that hypothesis. Given his criterion for when a
  separate discipline is needed, physics would then suffice.\<close>
lemma material_only_hypothesis:
  fixes materialOnly separateScienceNeeded :: "bool"
    and aspectOfBeing reachedByPhysics :: "'a \<Rightarrow> bool"
  assumes premise_materialScope: "materialOnly \<longrightarrow> (\<forall>x. aspectOfBeing x \<longrightarrow> reachedByPhysics x)"
      and premise_distinctNeed: "separateScienceNeeded \<longrightarrow> (\<exists>x. aspectOfBeing x \<and> \<not> reachedByPhysics x)"
  shows "materialOnly \<longrightarrow> \<not> separateScienceNeeded"
  using assms by metis

text \<open>DM 2.3, paragraphs 7–11, 13–16. If being were a distinct constituent of a thing, that constituent
  would itself be something determinate. God supplies a second test. The common concept of being
  applies to God, while divine simplicity excludes distinct intrinsic constituents. Abstracting one
  aspect in thought consequently gives insufficient evidence for a distinction within the object.\<close>
lemma no_separate_constituent_of_being:
  fixes god :: "'a"
    and beingAspect divineAspect :: "'b"
    and abstractsFrom :: "'b \<Rightarrow> 'b \<Rightarrow> bool"
    and reallyDistinctIn :: "'a \<Rightarrow> 'b \<Rightarrow> 'b \<Rightarrow> bool"
  assumes premise_precision: "abstractsFrom beingAspect divineAspect"
      and premise_simplicity: "(\<forall>a b. \<not> reallyDistinctIn god a b)"
  shows "\<not> ((\<forall>a b. abstractsFrom a b \<longrightarrow> reallyDistinctIn god a b))"
  using assms by blast

text \<open>DM 2.5, paragraphs 5–10, 16–18. A feature that differentiates one kind from another, or specifies a
  way of being, is itself something if it is positive and real. Being therefore figures in the
  feature’s own account. Negative descriptions and classifications due solely to something external
  require separate arguments.\<close>
lemma being_in_every_positive_difference:
  fixes difference mode positive realDetermination includesBeing :: "'a \<Rightarrow> bool"
  assumes premise_differences: "(\<forall>x. difference x \<longrightarrow> positive x \<longrightarrow> realDetermination x)"
      and premise_modes: "(\<forall>x. mode x \<longrightarrow> positive x \<longrightarrow> realDetermination x)"
      and premise_intrinsic: "(\<forall>x. realDetermination x \<longrightarrow> includesBeing x)"
  shows "(\<forall>x. (difference x \<or> mode x) \<longrightarrow> positive x \<longrightarrow> includesBeing x)"
  using assms by blast

text \<open>DM 2.6, paragraphs 3, 5–12. The concept of substance specifies a way of being that the broader
  concept leaves open. It applies to fewer things. A narrower extension is compatible with a simple
  concept. Treating the restriction as a further component wholly outside being would require that
  component itself to be nothing.\<close>
lemma contraction_by_more_express_conception:
  fixes substance being :: "'a \<Rightarrow> bool"
    and accident :: "'a"
  assumes premise_determination: "(\<forall>x. substance x \<longrightarrow> being x)"
      and premise_otherMode: "being accident \<and> \<not> substance accident"
  shows "((\<forall>x. substance x \<longrightarrow> being x)) \<and> \<not> ((\<forall>x. being x \<longrightarrow> substance x))"
  using assms by blast

text \<open>DM 2.6, paragraphs 5–12. A positive difference wholly outside being would have to be both real and
  outside the range of what is. If every real difference falls within that range, no such difference
  can explain how a more specific concept restricts a general one.\<close>
lemma determination_without_an_external_difference:
  fixes positiveDifference realDetermination being :: "'a \<Rightarrow> bool"
    and expressesMorePrecisely :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and substanceConcept beingConcept :: "'a"
  assumes premise_reality: "(\<forall>d. positiveDifference d \<longrightarrow> realDetermination d)"
      and premise_transcendence: "(\<forall>d. realDetermination d \<longrightarrow> being d)"
      and premise_determinateConception: "expressesMorePrecisely substanceConcept beingConcept"
  shows "expressesMorePrecisely substanceConcept beingConcept \<and> \<not> ((\<exists>d. positiveDifference d \<and> \<not> being d))"
  using assms by blast

end
