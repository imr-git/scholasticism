theory CausesXII
  imports Main
begin

text \<open>DM XII.1, paragraphs 5–7, 25–26, 30–33. A change can start from a lack. A person who learns
    once lacked that knowledge, but the lack contributed nothing to the knowledge acquired.
    Suárez calls the starting point a principle. Every cause is a principle, and the example
    explains why the converse fails. The divine processions raise a further question about
    positive principles.\<close>
lemma dm_12_01_priority_and_causation:
    fixes causes principle contributesToExistence :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and p change :: "'a"
    assumes premise_cause_principle: "\<forall> x y. causes x y \<longrightarrow> principle x y"
      and premise_communication: "\<forall> x y. causes x y \<longrightarrow> contributesToExistence x y"
      and premise_starting_point: "principle p change"
      and premise_privation: "\<not> contributesToExistence p change"
    shows "(\<forall> x y. causes x y \<longrightarrow> principle x y) \<and> (\<exists> x. principle x change \<and> \<not> causes x change)"
  using assms by blast

text \<open>DM XII.2, paragraphs 4, 7–9, 12. Two descriptions can imply one another without either thing
    contributing to the other’s existence. A cause in the strict sense contributes to the
    existence or constitution of something distinct from itself. A thing’s constituents can make
    that contribution from within, as can an agent that produces it.\<close>
lemma dm_12_02_dependence_in_being:
    fixes causes principle contributesToExistence dependsForExistenceOn distinctBeing :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and x y :: "'a"
    assumes premise_definition: "causes x y \<longleftrightarrow> principle x y \<and> contributesToExistence x y"
      and premise_participation: "contributesToExistence x y \<longrightarrow> dependsForExistenceOn y x \<and> distinctBeing y x"
      and premise_correlation_only: "\<not> dependsForExistenceOn y x"
    shows "\<not> causes x y"
  using assms by blast

text \<open>DM XII.2, paragraphs 4–8. The same dependence can be described from either side. A principle
    counts as a cause when something owes its distinct being to that principle’s own
    contribution. Conversely, if the recipient owes its being to the source in this way, the
    source meets both requirements for a cause.\<close>
lemma dm_12_02_communication_and_dependence:
    fixes causes principleOf communicatesBeingPerSe receivesDistinctBeingFrom dependsForBeingOn :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and x y :: "'a"
    assumes premise_proper_cause: "causes x y \<longleftrightarrow> principleOf x y \<and> communicatesBeingPerSe x y"
      and premise_communication: "communicatesBeingPerSe x y \<longrightarrow> receivesDistinctBeingFrom y x"
      and premise_reception: "receivesDistinctBeingFrom y x \<longrightarrow> principleOf x y \<and> communicatesBeingPerSe x y"
      and premise_dependence: "dependsForBeingOn y x \<longleftrightarrow> receivesDistinctBeingFrom y x"
    shows "causes x y \<longleftrightarrow> dependsForBeingOn y x"
  using assms by blast

text \<open>DM XII.3, paragraphs 2–3, 10–12, 19–21. Ask what an effect is made of, what makes it the kind
    of thing it is, what produces it, and what it is for. The first two questions concern its
    constituents, matter and form. The other two concern its producer and its end. These four
    roles admit subdivisions, and one thing can fill more than one role.\<close>
lemma dm_12_03_four_causal_roles:
    fixes causes intrinsic extrinsic matter form agent endFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
      and x e :: "'a"
    assumes premise_division: "causes x e \<longleftrightarrow> intrinsic x e \<or> extrinsic x e"
      and premise_constituents: "intrinsic x e \<longleftrightarrow> matter x e \<or> form x e"
      and premise_external_roles: "extrinsic x e \<longleftrightarrow> agent x e \<or> endFor x e"
    shows "causes x e \<longleftrightarrow> (matter x e \<or> form x e) \<or> agent x e \<or> endFor x e"
  using assms by blast

end
