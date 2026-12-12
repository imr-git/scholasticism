theory Foundations03
  imports Main
begin

text \<open>DM 3.1, paragraphs 5–6, 8–12. A further positive feature wholly distinct in essence from being would
  itself have to be something. This rules out treating the attributes of being as additions of that
  sort. They can still tell us something about an object through a negation or through how the
  object stands to something else.\<close>
lemma attributes_of_being:
  fixes positive essentiallyDistinctAttribute includesBeingEssentially :: "'a \<Rightarrow> bool"
  assumes premise_transcendence: "(\<forall>x. positive x \<longrightarrow> includesBeingEssentially x)"
      and premise_distinctPassion: "(\<forall>x. essentiallyDistinctAttribute x \<longrightarrow> \<not> includesBeingEssentially x)"
  shows "\<not> (\<exists>x. positive x \<and> essentiallyDistinctAttribute x)"
  using assms by blast

text \<open>DM 3.1, paragraphs 5–6, 10–12. Gold can be genuine gold and form one thing before anyone judges it
  to be so. A fact about its lack of division or its suitability for comparison can make the
  judgment correct without adding a further item within the gold.\<close>
lemma grounded_attribute_without_a_new_entity:
  fixes gold :: "'a"
    and realThing actuallyUndivided one judgedByAThinker :: "'a \<Rightarrow> bool"
  assumes premise_entity: "realThing gold"
      and premise_indivision: "actuallyUndivided gold"
      and premise_withoutThought: "\<not> judgedByAThinker gold"
      and premise_foundedAttribution: "(\<forall>x. realThing x \<longrightarrow> actuallyUndivided x \<longrightarrow> one x)"
  shows "(\<exists>x. one x \<and> \<not> judgedByAThinker x)"
  using assms by blast

text \<open>DM 3.2, paragraphs 3–9. Suárez derives three attributes from a division of cases. One expresses a
  thing’s lack of internal division. The other two concern its relation to a capacity with
  unrestricted scope, either understanding or desire. These yield truth and goodness. The terms
  “thing” and “something” supply no further case.\<close>
lemma three_transcendental_properties:
  fixes one truth good :: "'a"
    and proper absolute intellectual appetitive :: "'a \<Rightarrow> bool"
  assumes premise_ways: "(\<forall>x. proper x \<longrightarrow> absolute x \<or> intellectual x \<or> appetitive x)"
      and premise_indivision: "(\<forall>x. absolute x \<longrightarrow> x = one)"
      and premise_intellect: "(\<forall>x. intellectual x \<longrightarrow> x = truth)"
      and premise_appetite: "(\<forall>x. appetitive x \<longrightarrow> x = good)"
      and premise_instances: "proper one \<and> proper truth \<and> proper good"
  shows "(\<forall>x. proper x \<longleftrightarrow> x = one \<or> x = truth \<or> x = good)"
  using assms by blast

text \<open>DM 3.2, paragraphs 7–10. Suárez explains unity without reference to a mind, truth by reference to
  understanding, and goodness by reference to desire. Given his premises that the nonrelational is
  explanatorily prior to the relational and that understanding is prior to desire, unity comes
  first, then truth, then goodness. This order concerns explanation.\<close>
lemma order_of_transcendentals:
  fixes unity truth goodness :: "'a"
    and absolute relative intellectual appetitive :: "'a \<Rightarrow> bool"
    and prior :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_conditions: "absolute unity \<and> relative truth \<and> intellectual truth \<and> appetitive goodness"
      and premise_absoluteFirst: "(\<forall>a b. absolute a \<longrightarrow> relative b \<longrightarrow> prior a b)"
      and premise_intellectFirst: "(\<forall>a b. intellectual a \<longrightarrow> appetitive b \<longrightarrow> prior a b)"
      and premise_transitive: "(\<forall>a b c. prior a b \<longrightarrow> prior b c \<longrightarrow> prior a c)"
  shows "prior unity truth \<and> prior truth goodness \<and> prior unity goodness"
  using assms by blast

text \<open>DM 3.2, paragraphs 3, 7–9. Even if being one, being true and being good apply to exactly the same
  things, their meanings differ. Unity expresses an internal condition. Truth and goodness refer to
  different capacities, understanding and desire.\<close>
lemma three_formally_distinct_properties:
  fixes one truth goodness :: "'a"
    and connotesIntellect connotesAppetite :: "'a \<Rightarrow> bool"
  assumes premise_unityAbsolute: "\<not> connotesIntellect one \<and> \<not> connotesAppetite one"
      and premise_truthMark: "connotesIntellect truth \<and> \<not> connotesAppetite truth"
      and premise_goodMark: "connotesAppetite goodness"
  shows "one \<noteq> truth \<and> one \<noteq> goodness \<and> truth \<noteq> goodness"
  using assms by blast

text \<open>DM 3.3, paragraphs 2–3, 6–11. A direct proof uses premises about the object or about a previously
  established attribute. A reductio shows that denying a proposed conclusion commits one to both
  asserting and denying the same predicate in the same respect. Noncontradiction licenses the last
  step. The particular premises still do the work of reaching the contradiction.\<close>
lemma noncontradiction_in_reductio:
  fixes thesis :: "bool"
    and holds :: "'a \<Rightarrow> bool"
    and witness :: "'a"
  assumes premise_affirmation: "\<not> thesis \<longrightarrow> holds witness"
      and premise_denial: "\<not> thesis \<longrightarrow> \<not> holds witness"
  shows "thesis"
  using assms by blast

end
