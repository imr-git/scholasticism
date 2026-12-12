theory Foundations01
  imports Main
begin

text \<open>DM 1.2, paragraphs 12–17, 24–28. Metaphysics asks about features that can be present independently
  of matter, and about features it must study to answer those questions. Being a substance meets the
  first test. Belonging to a particular material species can fail both.\<close>
lemma proper_aspects_of_metaphysics:
  fixes substanceAspect materialSpecies :: "'a"
    and canBeIndependentOfMatter needed investigated :: "'a \<Rightarrow> bool"
  assumes premise_scope: "(\<forall>x. investigated x \<longleftrightarrow> canBeIndependentOfMatter x \<or> needed x)"
      and premise_substanceAbstracts: "canBeIndependentOfMatter substanceAspect"
      and premise_materialAsSuch: "\<not> canBeIndependentOfMatter materialSpecies \<and> \<not> needed materialSpecies"
  shows "investigated substanceAspect \<and> \<not> investigated materialSpecies"
  using assms by blast

text \<open>DM 1.3, paragraphs 9–12. The inquiry into immaterial substances and the inquiry into attributes that
  apply to everything investigate their objects in the same respect. If this respect individuates a
  discipline, they belong to one discipline. Its practitioners can still acquire distinct bodies of
  expertise.\<close>
lemma unity_of_metaphysics:
  fixes inquiryIntoImmaterialSubstances inquiryIntoUniversalAttributes :: "'a"
    and respectOfInquiry species :: "'a \<Rightarrow> 'b"
  assumes premise_sameAbstraction: "respectOfInquiry inquiryIntoImmaterialSubstances = respectOfInquiry inquiryIntoUniversalAttributes"
      and premise_individuation: "(\<forall>x y. respectOfInquiry x = respectOfInquiry y \<longrightarrow> species x = species y)"
  shows "(\<exists>k. species inquiryIntoImmaterialSubstances = k \<and> species inquiryIntoUniversalAttributes = k)"
  using assms by blast

text \<open>DM 1.4, paragraphs 2–8, 10, 19–26, 30–34. Metaphysics aims directly at understanding what exists. It
  can serve other disciplines by clarifying their subject matter and defending their principles by
  reductio. This service is compatible with pursuing understanding for its own sake. The systematic
  study of valid inference belongs to logic.\<close>
lemma contemplation_and_service:
  fixes metaphysics another :: "'a"
    and immediateAim :: "'a \<Rightarrow> 'b"
    and truth :: "'b"
    and aimsAtPractice :: "'a \<Rightarrow> bool"
    and defends assists :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_endsInTruth: "immediateAim metaphysics = truth"
      and premise_contemplation: "(\<forall>x. immediateAim x = truth \<longrightarrow> \<not> aimsAtPractice x)"
      and premise_defence: "defends metaphysics another"
      and premise_help: "(\<forall>x y. defends x y \<longrightarrow> assists x y)"
  shows "\<not> aimsAtPractice metaphysics \<and> assists metaphysics another"
  using assms by blast

text \<open>DM 1.4, paragraphs 25–33. A metaphysician can defend a first principle by deriving a contradiction
  from its denial. A logician can explain what makes that inference valid. Using an inference and
  studying its form give the two disciplines distinct roles.\<close>
lemma instruments_of_demonstration:
  fixes metaphysics dialectic reductio :: "'a"
    and employs teachesForm :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_defence: "employs metaphysics reductio"
      and premise_method: "teachesForm dialectic reductio"
      and premise_dialecticalOffice: "(\<forall>a. teachesForm a reductio \<longrightarrow> a = dialectic)"
      and premise_differentOffices: "metaphysics \<noteq> dialectic"
  shows "employs metaphysics reductio \<and> teachesForm dialectic reductio \<and> \<not> teachesForm metaphysics reductio"
  using assms by blast

text \<open>DM 1.5, paragraphs 2–7, 14–15, 26–33, 47–53. Metaphysics pursues truth for its own sake, assesses
  first principles and investigates ultimate causes. These are Suárez’s criteria for theoretical
  wisdom attainable by human reason. A different discipline can have independently evident
  principles, and a particular mathematical conclusion can be more certain to us.\<close>
lemma metaphysics_as_wisdom:
  fixes metaphysics another :: "'a"
    and truthForItself firstPrinciples firstCauses speculative wise independent subalternated :: "'a \<Rightarrow> bool"
  assumes premise_marks: "truthForItself metaphysics \<and> firstPrinciples metaphysics \<and> firstCauses metaphysics"
      and premise_speculation: "(\<forall>x. truthForItself x \<longrightarrow> speculative x)"
      and premise_wisdom: "(\<forall>x. speculative x \<longrightarrow> firstPrinciples x \<longrightarrow> firstCauses x \<longrightarrow> wise x)"
      and premise_ownEvidence: "independent another"
      and premise_subalternation: "(\<forall>x. subalternated x \<longrightarrow> \<not> independent x)"
  shows "speculative metaphysics \<and> wise metaphysics \<and> \<not> subalternated another"
  using assms by blast

text \<open>DM 1.6, paragraphs 7–9, 13–14, 31–34. Suárez ranks inquiries by their contribution to the
  characteristic aim of human understanding. Given his ranking of metaphysics within theoretical
  inquiry and of theoretical over practical inquiry for this purpose, transitivity puts metaphysics
  first. The conclusion concerns what it is fitting to seek. Actual preferences can vary.\<close>
lemma natural_desire_for_wisdom:
  fixes wisdom :: "'a"
    and science speculative :: "'a \<Rightarrow> bool"
    and atLeastAsDesirable :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_highestSpeculative: "(\<forall>x. speculative x \<longrightarrow> atLeastAsDesirable wisdom x)"
      and premise_speculativePriority: "(\<forall>x. science x \<longrightarrow> (\<exists>y. speculative y \<and> atLeastAsDesirable y x))"
      and premise_transitive: "(\<forall>x y z. atLeastAsDesirable x y \<longrightarrow> atLeastAsDesirable y z \<longrightarrow> atLeastAsDesirable x z)"
  shows "(\<forall>x. science x \<longrightarrow> atLeastAsDesirable wisdom x)"
  using assms by blast

end
