theory Foundations06
  imports Main
begin

text \<open>DM 6.1, paragraphs 8–14. Each individual has its own instance of its kind’s nature. Two individuals
  can resemble one another closely enough to fall under a common concept while each instance remains
  numerically distinct.\<close>
lemma formal_and_individual_unity:
  fixes peter paul :: "'a"
    and natureOf unityOfInstantiatedNature :: "'a \<Rightarrow> 'b"
    and bearer :: "'b \<Rightarrow> 'a"
  assumes premise_distinctIndividuals: "peter \<noteq> paul"
      and premise_inItsBearer: "(\<forall>x. bearer (natureOf x) = x)"
      and premise_unityFollowsNature: "(\<forall>x y. unityOfInstantiatedNature x = unityOfInstantiatedNature y \<longrightarrow> natureOf x = natureOf y)"
  shows "unityOfInstantiatedNature peter \<noteq> unityOfInstantiatedNature paul"
  using assms by metis

text \<open>DM 6.2, paragraphs 10–14. Consider a nature as it exists in this individual. Both the individual and
  the realization of its nature are particular. A universal must be predicable of several
  individuals. Suárez locates that generality in the intellect’s way of considering the nature.\<close>
lemma universal_unity_requires_intellect:
  fixes priorToAbstraction numericallyOne formal predicableOfMany universal :: "'a \<Rightarrow> bool"
  assumes premise_inventory: "(\<forall>x. priorToAbstraction x \<longrightarrow> numericallyOne x \<or> formal x)"
      and premise_individualNumber: "(\<forall>x. numericallyOne x \<longrightarrow> \<not> predicableOfMany x)"
      and premise_individualForm: "(\<forall>x. formal x \<longrightarrow> \<not> predicableOfMany x)"
      and premise_universality: "(\<forall>x. universal x \<longrightarrow> predicableOfMany x)"
  shows "(\<forall>x. universal x \<longrightarrow> \<not> priorToAbstraction x)"
  using assms by blast

text \<open>DM 6.3, paragraphs 3–5. If a nature itself excluded individual determination, its instances would
  inherit that exclusion. Humanity as it exists in Peter is determinate to Peter. The abstraction by
  which we leave out such determinations is therefore a feature of our conception.\<close>
lemma no_separate_unity_of_precision:
  fixes humanNature peter :: "'a"
    and instantiates :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and abstractByItsOwnNature abstractedFromIndividuals :: "'a \<Rightarrow> bool"
  assumes premise_instantiation: "instantiates peter humanNature"
      and premise_inheritance: "(\<forall>i n. instantiates i n \<longrightarrow> abstractByItsOwnNature n \<longrightarrow> abstractedFromIndividuals i)"
      and premise_contraction: "\<not> abstractedFromIndividuals peter"
  shows "\<not> abstractByItsOwnNature humanNature"
  using assms by blast

text \<open>DM 6.4, paragraphs 2–3, 6, 10–12. What belongs numerically to this individual cannot in that same
  respect belong to several. Leaving out individual determinations in thought yields a content
  applicable to many. The nature makes that application possible, and the thinker supplies the
  abstraction.\<close>
lemma aptitude_for_many:
  fixes nature :: "'a"
    and abstracted grounded individuallyDeterminate hasGeneralApplication :: "'a \<Rightarrow> bool"
  assumes premise_commonAccount: "(\<forall>x. hasGeneralApplication x \<longleftrightarrow> abstracted x \<and> grounded x)"
      and premise_individual: "(\<forall>x. individuallyDeterminate x \<longrightarrow> \<not> abstracted x)"
      and premise_foundation: "grounded nature"
  shows "(abstracted nature \<longrightarrow> hasGeneralApplication nature) \<and> (individuallyDeterminate nature \<longrightarrow> \<not> hasGeneralApplication nature)"
  using assms by blast

text \<open>DM 6.5, paragraphs 1–3. Peter and Paul can resemble one another before anyone compares them. A
  thinker can capture this resemblance in a single content predicable of both. Generality thus
  depends on an intellectual act whose basis lies in the individuals themselves.\<close>
lemma universal_from_real_similarity:
  fixes peter paul :: "'a"
    and humanity :: "'b"
    and resembles :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and abstractsAs :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
    and predicableOf :: "'b \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_similarity: "resembles peter paul"
      and premise_abstraction: "resembles peter paul \<longrightarrow> abstractsAs peter humanity \<and> abstractsAs paul humanity"
      and premise_predication: "(\<forall>x a. abstractsAs x a \<longrightarrow> predicableOf a x)"
  shows "(\<exists>a. predicableOf a peter \<and> predicableOf a paul)"
  using assms by blast

text \<open>DM 6.6, paragraphs 6–12. A thinker can abstract a common content from just one instance. Explicitly
  relating the content to its instances requires a further act of comparison. A representation
  received by the intellect can help cause the act without itself carrying out either operation.\<close>
lemma abstraction_and_comparison:
  fixes directAct :: "'a"
    and abstracts compares commonContent explicitRelation :: "'a \<Rightarrow> bool"
  assumes premise_abstraction: "(\<forall>a. abstracts a \<longrightarrow> commonContent a)"
      and premise_reflection: "(\<forall>a. explicitRelation a \<longrightarrow> compares a)"
      and premise_directOnly: "abstracts directAct \<and> \<not> compares directAct"
  shows "commonContent directAct \<and> \<not> explicitRelation directAct"
  using assms by blast

text \<open>DM 6.7, paragraphs 2–8. A bodily nature exists in particular bodies and has physical causes there.
  Its being predicable of many arises through intellectual comparison. We can accordingly think
  about a bodily nature quite generally and without specifying a time. This explains the qualified
  sense in which Suárez calls such contents eternal.\<close>
lemma nature_and_its_universality:
  fixes humanity relation :: "'a"
    and realizedInAnIndividual bodily foundedOnComparison realRelation :: "'a \<Rightarrow> bool"
  assumes premise_embodied: "realizedInAnIndividual humanity"
      and premise_body: "realizedInAnIndividual humanity \<longrightarrow> bodily humanity"
      and premise_comparison: "foundedOnComparison relation"
      and premise_mentalRelation: "(\<forall>r. foundedOnComparison r \<longrightarrow> \<not> realRelation r)"
  shows "bodily humanity \<and> \<not> realRelation relation"
  using assms by blast

text \<open>DM 6.8, paragraphs 2–8, 14. A general term can express what an individual is, an essential component
  that leaves its kind open, or one that specifies its kind. Beyond essence, a term can express a
  necessarily connected or a contingent feature. These are the five traditional roles of species,
  genus, difference, distinctive property and accident. Individuality adds no sixth way to predicate
  a universal.\<close>
lemma five_predicables:
  fixes u :: "'a"
    and essential whole determinable necessary species genus difference property incidental :: "'a \<Rightarrow> bool"
  assumes premise_wholeEssence: "essential u \<longrightarrow> whole u \<longrightarrow> species u"
      and premise_potentialPart: "essential u \<longrightarrow> \<not> whole u \<longrightarrow> determinable u \<longrightarrow> genus u"
      and premise_formalPart: "essential u \<longrightarrow> \<not> whole u \<longrightarrow> \<not> determinable u \<longrightarrow> difference u"
      and premise_concomitant: "\<not> essential u \<longrightarrow> necessary u \<longrightarrow> property u"
      and premise_separable: "\<not> essential u \<longrightarrow> \<not> necessary u \<longrightarrow> incidental u"
  shows "species u \<or> genus u \<or> difference u \<or> property u \<or> incidental u"
  using assms by blast

text \<open>DM 6.9, paragraphs 8–12, 25. In a given individual, the more general feature and the determination
  specifying its kind have the same real basis. Their concepts differ because one leaves open what
  the other specifies. Comparing how the general feature is realized in a different animal
  introduces a different individual.\<close>
lemma genus_and_difference_in_one_nature:
  fixes genericAspect differentialAspect :: "'a"
    and ground :: "'a \<Rightarrow> 'b"
    and indeterminate :: "'a \<Rightarrow> bool"
  assumes premise_oneNature: "ground genericAspect = ground differentialAspect"
      and premise_determinable: "indeterminate genericAspect"
      and premise_determining: "\<not> indeterminate differentialAspect"
  shows "genericAspect \<noteq> differentialAspect \<and> ground genericAspect = ground differentialAspect"
  using assms by blast

text \<open>DM 6.10, paragraphs 4–7. Humanity includes both what humans share with other animals and what
  differentiates them. Saying that humanity includes animality can therefore be correct. Describing
  animality while explicitly excluding the differentiating feature cannot express the whole nature.
  The same qualification limits predication between abstract terms for genus and difference.\<close>
lemma abstract_predication:
  fixes humanity animality rationality :: "'a"
    and containsAspect :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_genericPart: "containsAspect humanity animality"
      and premise_specificPart: "containsAspect humanity rationality"
      and premise_preciseGenus: "\<not> containsAspect animality rationality"
  shows "containsAspect humanity animality \<and> humanity \<noteq> animality"
  using assms by blast

text \<open>DM 6.11, paragraphs 4–6. A genus leaves a specification open and a difference supplies it. Matter
  and form illustrate this pattern. Since we can also classify a finite immaterial nature in these
  terms, the distinction between genus and difference cannot always require physical matter.\<close>
lemma foundation_of_genus_and_difference:
  fixes angel :: "'a"
    and finite hasMatter sharesGrade determinableByDifference :: "'a \<Rightarrow> bool"
  assumes premise_immaterial: "finite angel \<and> \<not> hasMatter angel"
      and premise_commonGrade: "sharesGrade angel"
      and premise_conceptualComposition: "(\<forall>x. finite x \<longrightarrow> sharesGrade x \<longrightarrow> determinableByDifference x)"
  shows "(\<exists>x. determinableByDifference x \<and> \<not> hasMatter x)"
  using assms by blast

end
