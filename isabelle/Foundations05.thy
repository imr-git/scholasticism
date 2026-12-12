theory Foundations05
  imports Main
begin

text \<open>DM 5.1, paragraphs 3–6. Suppose two things had numerically the same individual being. They would
  then be identical. Suárez infers that whatever can exist directly is individual. A common nature
  may still exist in its individual instances.\<close>
lemma immediate_existence_is_individual:
  fixes immediatelyPossible :: "'a \<Rightarrow> bool"
    and realizedAs :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_determinate: "(\<forall>x. immediatelyPossible x \<longrightarrow> (\<exists>y. realizedAs x y))"
      and premise_identityOfEntity: "(\<forall>x y z. realizedAs x y \<longrightarrow> realizedAs x z \<longrightarrow> y = z)"
  shows "(\<forall>x. immediatelyPossible x \<longrightarrow> (\<exists>y. realizedAs x y \<and> ((\<forall>z. realizedAs x z \<longrightarrow> z = y))))"
  using assms by blast

text \<open>DM 5.2, paragraphs 8–9, 13, 16–21. The account of what makes Peter this individual includes more
  than the description of his species. Both descriptions concern Peter himself. The distinction
  between a species and its individual instances also applies to finite immaterial substances.
  Suárez makes an exception for the divine nature.\<close>
lemma individual_difference:
  fixes individualDescription kindDescription :: "'a"
    and realBasis :: "'a \<Rightarrow> 'b"
    and repeatable :: "'a \<Rightarrow> bool"
  assumes premise_oneReality: "realBasis individualDescription = realBasis kindDescription"
      and premise_individualIncommunicable: "\<not> repeatable individualDescription"
      and premise_speciesCommon: "repeatable kindDescription"
  shows "realBasis individualDescription = realBasis kindDescription \<and> individualDescription \<noteq> kindDescription"
  using assms by blast

text \<open>DM 5.2, paragraphs 21–22. Being this one belongs to Suárez’s account of the divine nature. A
  description preserving that feature cannot classify two distinct natures as instances of deity.
  The argument quantifies over natures.\<close>
lemma divine_nature_and_specific_community:
  fixes divineNature :: "'a"
    and trulyDeity purportedSpecies :: "'a \<Rightarrow> bool"
  assumes premise_intrinsicSingularity: "(\<forall>n. trulyDeity n \<longrightarrow> n = divineNature)"
      and premise_preservesAccount: "(\<forall>n. purportedSpecies n \<longrightarrow> trulyDeity n)"
  shows "\<not> ((\<exists>n m. purportedSpecies n \<and> purportedSpecies m \<and> n \<noteq> m))"
  using assms by metis

text \<open>DM 5.3, paragraphs 16–18, 26–34. Dimensions can help identify an individual and locate its
  production. A particular size already has an individual bearer, however. Appealing to that size to
  constitute the bearer’s individuality would reverse the explanatory order.\<close>
lemma designated_matter:
  fixes dimensions subject :: "'a"
    and presupposes constitutes indicates :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_quantityDepends: "presupposes dimensions subject"
      and premise_constitutivePriority: "(\<forall>x y. constitutes x y \<longrightarrow> \<not> presupposes x y)"
      and premise_sign: "indicates dimensions subject"
  shows "indicates dimensions subject \<and> \<not> constitutes dimensions subject"
  using assms by blast

text \<open>DM 5.4, paragraphs 4–7. The form of a material substance does most of the work in identifying it as
  an individual of its kind. Its matter also belongs to its intrinsic constitution. A criterion
  based on form alone therefore omits part of what constitutes the whole.\<close>
lemma form_is_principal_but_partial:
  fixes form matter :: "'a"
    and required explainedByForm :: "'a \<Rightarrow> bool"
  assumes premise_materialWhole: "required form \<and> required matter"
      and premise_principal: "explainedByForm form"
      and premise_materialContribution: "\<not> explainedByForm matter"
  shows "((\<exists>x. required x \<and> explainedByForm x)) \<and> \<not> ((\<forall>x. required x \<longrightarrow> explainedByForm x))"
  using assms by blast

text \<open>DM 5.5, paragraphs 2–6, 9–10. If existence is distinct from a nature, a particular nature must
  already be specified to explain why it receives this act of existence. If the two are identical in
  reality, existence supplies no further individuating item. What makes something an independently
  subsisting subject can distinguish subjects while presupposing individual natures.\<close>
lemma existence_presupposes_this_essence:
  fixes act essence :: "'a"
    and presupposes constitutes :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_distinctCase: "act \<noteq> essence \<longrightarrow> presupposes act essence"
      and premise_orderOfGround: "(\<forall>x y. presupposes x y \<longrightarrow> \<not> constitutes x y)"
  shows "\<not> (act \<noteq> essence \<and> constitutes act essence)"
  using assms by blast

text \<open>DM 5.5, paragraphs 6–10. Suárez considers a theological hypothetical in which different personal
  subjects assume the very same individual human nature. If the subjects differ in how they subsist,
  the shared nature is insufficient for their numerical identity.\<close>
lemma subsistence_and_the_individual_nature:
  fixes first second :: "'a"
    and natureOf subsistenceOf :: "'a \<Rightarrow> 'b"
  assumes premise_assumedNature: "natureOf first = natureOf second"
      and premise_differentSubsistence: "subsistenceOf first \<noteq> subsistenceOf second"
  shows "first \<noteq> second \<and> natureOf first = natureOf second"
  using assms by metis

text \<open>DM 5.6, paragraphs 2, 5, 14–16. A material composite has this matter and this form united in this
  particular way. Each is already individual. Their union figures in a full account of this whole,
  while the continued presence of its individual form can suffice for counting it as the same
  individual of its species.\<close>
lemma individual_constitution_of_a_composite:
  fixes matterOf formOf unionOf :: "'a \<Rightarrow> 'a"
    and constitutedBy :: "'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_constitution: "(\<forall>x. constitutedBy x (matterOf x) (formOf x) (unionOf x))"
      and premise_oneWhole: "(\<forall>x y m f u. constitutedBy x m f u \<longrightarrow> constitutedBy y m f u \<longrightarrow> x = y)"
  shows "(\<forall>x y. matterOf x = matterOf y \<longrightarrow> formOf x = formOf y \<longrightarrow> unionOf x = unionOf y \<longrightarrow> x = y)"
  using assms by metis

text \<open>DM 5.6, paragraphs 15–16. Suppose the same individual form persists. That suffices for counting the
  same individual of the species under Suárez’s criterion. Exact identity of the entire constitution
  also requires the same union of matter and form. The two identity judgments can therefore come
  apart.\<close>
lemma persistence_of_the_individual_form:
  fixes earlier later :: "'a"
    and individuatingForm union :: "'a \<Rightarrow> 'a"
    and sameIndividualOfSpecies sameEntireConstitution :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_denomination: "(\<forall>x y. individuatingForm x = individuatingForm y \<longrightarrow> sameIndividualOfSpecies x y)"
      and premise_unionRequired: "(\<forall>x y. sameEntireConstitution x y \<longrightarrow> union x = union y)"
      and premise_formPersists: "individuatingForm earlier = individuatingForm later"
      and premise_unionVaries: "union earlier \<noteq> union later"
  shows "sameIndividualOfSpecies earlier later \<and> \<not> sameEntireConstitution earlier later"
  using assms by blast

text \<open>DM 5.7, paragraphs 3–5. A bearer helps explain how a particular feature is produced and how we
  identify it. The same bearer can have successive numerically distinct features of the same type.
  Specifying the bearer alone is therefore insufficient to individuate the feature, which has its
  own particular reality.\<close>
lemma accidental_forms_and_their_subject:
  fixes first second :: "'a"
    and bearerOf :: "'a \<Rightarrow> 'b"
  assumes premise_sameSubject: "bearerOf first = bearerOf second"
      and premise_distinctForms: "first \<noteq> second"
  shows "\<not> ((\<forall>x y. bearerOf x = bearerOf y \<longrightarrow> x = y))"
  using assms by blast

text \<open>DM 5.8, paragraphs 15–20, 23. One subject can have simultaneous states of representation of the same
  kind directed at different objects. The objects distinguish these states. In cases where a
  receptive capacity is already fully exercised, the subject’s capacity can itself rule out a
  duplicate.\<close>
lemma coexistence_of_accidents:
  fixes first second :: "'a"
    and objectOfState :: "'a \<Rightarrow> 'b"
    and sameSubject simultaneous sameSpecies :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_reception: "sameSubject first second \<and> simultaneous first second \<and> sameSpecies first second"
      and premise_differentObjects: "objectOfState first \<noteq> objectOfState second"
  shows "(\<exists>x y. sameSubject x y \<and> simultaneous x y \<and> sameSpecies x y \<and> x \<noteq> y)"
  using assms by blast

text \<open>DM 5.9, paragraphs 3–7. In the ordinary course of created causes, a feature produced after an
  earlier feature was destroyed is a new particular, even in the same bearer. The nonreturn premise
  concerns ordinary causal powers. Merely occurring at different times is insufficient for numerical
  distinctness.\<close>
lemma successive_accidents:
  fixes oldForm newForm :: "'a"
    and bearerOf :: "'a \<Rightarrow> 'b"
    and survives :: "'a \<Rightarrow> bool"
  assumes premise_sameBearer: "bearerOf oldForm = bearerOf newForm"
      and premise_naturallyLost: "\<not> survives oldForm"
      and premise_wouldReturn: "oldForm = newForm \<longrightarrow> survives oldForm"
  shows "(\<exists>x y. bearerOf x = bearerOf y \<and> x \<noteq> y)"
  using assms by blast

end
