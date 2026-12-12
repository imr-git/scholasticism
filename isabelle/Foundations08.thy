theory Foundations08
  imports Main
begin

text \<open>DM 8.1, paragraphs 3–8. An affirmation is true when its predicate applies as asserted. A denial is
  true when the predicate fails to apply as denied. A sentence can express either judgment. It is
  the thinker who undertakes the commitment to how things stand.\<close>
lemma truth_of_composition_and_division:
  fixes affirms denies :: "'a"
    and content :: "'b"
    and stateObtains :: "'b \<Rightarrow> bool"
    and trueJudgment :: "'a \<Rightarrow> bool"
  assumes premise_affirmation: "trueJudgment affirms \<longleftrightarrow> stateObtains content"
      and premise_negation: "trueJudgment denies \<longleftrightarrow> \<not> stateObtains content"
  shows "(trueJudgment affirms \<or> trueJudgment denies) \<and> \<not> (trueJudgment affirms \<and> trueJudgment denies)"
  using assms by blast

text \<open>DM 8.2, paragraphs 6–10, 16–18. Hold fixed the intrinsic character of a judgment and vary whether
  the object is as represented. Its truth value can change. An extra intrinsic feature of the act
  cannot be required to account for that change.\<close>
lemma truth_connotes_the_object:
  fixes atFirst atSecond :: "'a"
    and intrinsicCharacter :: "'a \<Rightarrow> 'b"
    and objectIsAsRepresented trueJudgment :: "'a \<Rightarrow> bool"
  assumes premise_sameAct: "intrinsicCharacter atFirst = intrinsicCharacter atSecond"
      and premise_change: "objectIsAsRepresented atFirst \<and> \<not> objectIsAsRepresented atSecond"
      and premise_connotation: "(\<forall>x. trueJudgment x \<longleftrightarrow> objectIsAsRepresented x)"
  shows "\<not> ((\<forall>x y. intrinsicCharacter x = intrinsicCharacter y \<longrightarrow> (trueJudgment x \<longleftrightarrow> trueJudgment y)))"
  using assms by metis

text \<open>DM 8.3, paragraphs 6–9, 17–19. A concept can represent an object accurately. A judgment additionally
  asserts that things are as represented. Making a true judgment requires no second assertion that
  the first agrees with reality.\<close>
lemma simple_and_complex_truth:
  fixes nonassertiveThought judgmentAct :: "'a"
    and faithful asserts correctRepresentation trueAsAssertion :: "'a \<Rightarrow> bool"
  assumes premise_instances: "faithful nonassertiveThought \<and> \<not> asserts nonassertiveThought \<and> faithful judgmentAct \<and> asserts judgmentAct"
      and premise_representation: "(\<forall>a. faithful a \<longrightarrow> correctRepresentation a)"
      and premise_judgmental: "(\<forall>a. trueAsAssertion a \<longleftrightarrow> faithful a \<and> asserts a)"
  shows "correctRepresentation nonassertiveThought \<and> \<not> trueAsAssertion nonassertiveThought \<and> trueAsAssertion judgmentAct"
  using assms by blast

text \<open>DM 8.4, paragraphs 2–8. A thinker can entertain a false proposition without accepting it. Falsity as
  a cognitive error requires judgment. Suárez allows a simpler apprehension to exhibit truth insofar
  as it already involves a limited judgment.\<close>
lemma truth_requires_judgment:
  fixes entertaining :: "'a"
    and hasJudgment judgesTruly falseJudgment :: "'a \<Rightarrow> bool"
  assumes premise_suspension: "\<not> hasJudgment entertaining"
      and premise_truthRequiresAct: "(\<forall>a. judgesTruly a \<longrightarrow> hasJudgment a)"
      and premise_errorRequiresAct: "(\<forall>a. falseJudgment a \<longrightarrow> hasJudgment a)"
  shows "\<not> judgesTruly entertaining \<and> \<not> falseJudgment entertaining"
  using assms by blast

text \<open>DM 8.5, paragraphs 1–6. As a representation, an artisan’s design can be assessed for accuracy
  against its object. As a plan for making something, it supplies the standard against which the
  finished artifact is assessed. The direction of assessment depends on which role the design
  occupies.\<close>
lemma practical_truth_and_exemplar:
  fixes plan house :: "'a"
    and represents isDesignFor assessedAgainstObject assessedAgainstDesign :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes premise_art: "represents plan house \<and> isDesignFor plan house"
      and premise_cognitiveMeasure: "(\<forall>a x. represents a x \<longrightarrow> assessedAgainstObject a x)"
      and premise_productiveMeasure: "(\<forall>a x. isDesignFor a x \<longrightarrow> assessedAgainstDesign x a)"
  shows "assessedAgainstObject plan house \<and> assessedAgainstDesign house plan"
  using assms by blast

text \<open>DM 8.6, paragraphs 1–3. A denial gets things right when the proposed predication fails, just as an
  affirmation gets things right when it holds. In either case the thinker can make a true judgment
  without a further judgment about its truth.\<close>
lemma truth_belongs_equally_to_denial:
  fixes s :: "'a"
    and predicateHolds trueAffirmation trueDenial :: "'a \<Rightarrow> bool"
  assumes premise_affirming: "(\<forall>x. trueAffirmation x \<longleftrightarrow> predicateHolds x)"
      and premise_denying: "(\<forall>x. trueDenial x \<longleftrightarrow> \<not> predicateHolds x)"
  shows "trueDenial s \<longleftrightarrow> \<not> trueAffirmation s"
  using assms by blast

text \<open>DM 8.7, paragraphs 24–29, 33–37. Suárez calls an object true insofar as an intellect can represent
  it as it is. The basis for this capacity lies in the object. It need never actually be considered
  by a human thinker. A product can also be assessed against its maker’s design.\<close>
lemma transcendental_truth_of_things:
  fixes realBeing trueThing :: "'a \<Rightarrow> bool"
    and representableAsItIs :: "'a \<Rightarrow> 'b \<Rightarrow> bool"
  assumes premise_intelligibility: "(\<forall>x. realBeing x \<longrightarrow> (\<exists>i. representableAsItIs x i))"
      and premise_connotation: "(\<forall>x. trueThing x \<longleftrightarrow> realBeing x \<and> ((\<exists>i. representableAsItIs x i)))"
  shows "(\<forall>x. trueThing x \<longleftrightarrow> realBeing x)"
  using assms by blast

text \<open>DM 8.8, paragraphs 8–13. A false judgment can still be a genuine act of judging. Truth applies
  primarily to judgments by their agreement with their objects. Calling a thing true insofar as it
  can be represented accurately is a derivative use. A third attribution, calling an object truly
  judged, refers to an actual judgment.\<close>
lemma two_senses_of_truth:
  fixes judgmentAct :: "'a"
    and realAct trueThing judgesTruly agrees :: "'a \<Rightarrow> bool"
  assumes premise_realJudgment: "realAct judgmentAct"
      and premise_entityTruth: "(\<forall>x. realAct x \<longrightarrow> trueThing x)"
      and premise_discordance: "\<not> agrees judgmentAct"
      and premise_cognitiveTruth: "(\<forall>x. judgesTruly x \<longrightarrow> agrees x)"
  shows "(\<exists>x. trueThing x \<and> \<not> judgesTruly x)"
  using assms by blast

end
