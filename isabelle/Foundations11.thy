theory Foundations11
  imports Main
begin

text \<open>DM 11.1, paragraphs 2–4, 8–12, 17–18. Something is bad for a subject in the relevant intrinsic sense
  when it lacks a feature it ought to have. Lacking something it was never due supplies no such
  defect. An action can be real and powerful while falling short of the standard governing it.\<close>
lemma evil_as_privation:
  fixes subject :: "'a"
    and dueToSubject present :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
    and hasIntrinsicDefect :: "'a \<Rightarrow> bool"
  assumes premise_privation: "(\<forall>x. hasIntrinsicDefect x \<longleftrightarrow> (\<exists>p. dueToSubject x p \<and> \<not> present x p))"
      and premise_integrity: "(\<forall>p. dueToSubject subject p \<longrightarrow> present subject p)"
  shows "\<not> hasIntrinsicDefect subject"
  using assms by blast

text \<open>DM 11.1, paragraphs 8–12, 17–18. Heat can be good in its own respect and harmful to water. Harm to
  one thing and a defect in another are distinct claims. An intrinsic defect requires the absence of
  something due to the subject in the respect at issue.\<close>
lemma privation_and_harm_to_another:
  fixes heat water :: "'a"
    and goodInItself evilInItself lacksDuePerfection :: "'a \<Rightarrow> bool"
    and harms :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_intrinsicAlternatives: "(\<forall>x. evilInItself x \<longrightarrow> goodInItself x \<or> lacksDuePerfection x)"
      and premise_inSameRespect: "(\<forall>x. goodInItself x \<longrightarrow> \<not> evilInItself x)"
      and premise_opposition: "goodInItself heat \<and> harms heat water"
  shows "((\<forall>x. evilInItself x \<longrightarrow> lacksDuePerfection x)) \<and> (harms heat water \<and> \<not> evilInItself heat)"
  using assms by blast

text \<open>DM 11.2, paragraphs 3–7. A fault is a defect in a free act or omission. A punishment is a further
  loss incurred on account of fault. To classify every relevant loss to a rational creature under
  one of these headings, Suárez adds a premise about providence. A natural loss considered on its
  own can escape the division.\<close>
lemma fault_and_punishment:
  fixes rationalEvil disorderedFreeAct incurredForFault fault punishment :: "'a \<Rightarrow> bool"
  assumes premise_culpability: "(\<forall>x. fault x \<longleftrightarrow> disorderedFreeAct x)"
      and premise_penalty: "(\<forall>x. punishment x \<longleftrightarrow> \<not> disorderedFreeAct x \<and> incurredForFault x)"
      and premise_providence: "(\<forall>x. rationalEvil x \<longrightarrow> \<not> disorderedFreeAct x \<longrightarrow> incurredForFault x)"
  shows "(\<forall>x. rationalEvil x \<longrightarrow> (fault x \<or> punishment x) \<and> \<not> (fault x \<and> punishment x))"
  using assms by blast

text \<open>DM 11.3, paragraphs 2–6, 8, 12–18, 21–24. A lack presupposes a subject capable of the missing
  feature. Producing one feature can cause the loss of another, and a defective process can fail to
  produce what is due. The loss itself supplies neither a positive constituent nor an end simply as
  a loss. An agent can deliberately impose a loss for a therapeutic purpose.\<close>
lemma causes_of_evil:
  fixes evil good capable :: "'a \<Rightarrow> bool"
    and deprives arisesFrom incidentalEffect :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_privation: "(\<forall>e. evil e \<longrightarrow> (\<exists>s. deprives e s \<and> capable s))"
      and premise_subjectGood: "(\<forall>s. capable s \<longrightarrow> good s)"
      and premise_production: "(\<forall>e. evil e \<longrightarrow> (\<exists>a. arisesFrom e a))"
      and premise_incidental: "(\<forall>e a. evil e \<longrightarrow> arisesFrom e a \<longrightarrow> incidentalEffect e a)"
  shows "(\<forall>e. evil e \<longrightarrow> ((\<exists>s. deprives e s \<and> good s)) \<and> ((\<exists>a. incidentalEffect e a)))"
  using assms by blast

text \<open>DM 11.3, paragraphs 5–6, 12–18. When an agent introduces a feature incompatible with an earlier one,
  a single change explains both the new feature and the loss. The new feature is what the production
  directly brings about. A physician can nevertheless intend the associated loss as a means to
  recovery.\<close>
lemma incidental_production_of_a_privation:
  fixes agent form loss :: "'a"
    and introduces follows incidental producesAsEnd :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_action: "introduces agent form"
      and premise_opposedGoodLost: "follows loss form"
      and premise_perSeTerm: "(\<forall>a f e. introduces a f \<longrightarrow> follows e f \<longrightarrow> incidental a e)"
      and premise_intrinsicEnd: "(\<forall>a e. incidental a e \<longrightarrow> \<not> producesAsEnd a e)"
  shows "incidental agent loss \<and> \<not> producesAsEnd agent loss"
  using assms by blast

text \<open>DM 11.4, paragraphs 2–4. A subject possessing everything due to it is a counterexample to the claim
  that every being is bad simply in virtue of existing. Conversely, a lack can be called bad even
  though it has no positive existence in its own right.\<close>
lemma evil_is_not_a_transcendental:
  fixes intact privation :: "'a"
    and being evil :: "'a \<Rightarrow> bool"
  assumes premise_completeBeing: "being intact \<and> \<not> evil intact"
      and premise_lossOfDueGood: "evil privation \<and> \<not> being privation"
  shows "\<not> ((\<forall>x. being x \<longrightarrow> evil x)) \<and> \<not> ((\<forall>x. evil x \<longrightarrow> being x))"
  using assms by blast

end
