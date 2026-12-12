theory Aquinas_ContraryJudgmentsAndTheirSubjects
  imports Aquinas_ProperSensiblesAndFallibleDefinitions
begin

lemma simple_negation_and_a_false_judgment_have_different_subject_requirements:
  fixes unjudged :: "'kind"
    and hasJudgment trueAssessment falseAssessment :: "'kind \<Rightarrow> bool"
  assumes "\<not> hasJudgment unjudged"
    "\<forall> x. trueAssessment x \<longrightarrow> hasJudgment x"
    "\<forall> x. falseAssessment x \<longrightarrow> hasJudgment x"
  shows "\<not> trueAssessment unjudged \<and> \<not> falseAssessment unjudged"
  using assms by auto

lemma an_actor_can_bear_a_true_and_a_false_description_under_different_respects:
  fixes actor hector :: "'kind"
    and portrays :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and trueActor :: "'kind \<Rightarrow> bool"
  assumes "portrays actor hector \<and> actor \<noteq> hector"
    "\<forall> x y. portrays x y \<longrightarrow> trueActor x"
  shows "trueActor actor \<and> portrays actor hector \<and> actor \<noteq> hector"
  using roscius_is_truly_an_actor_and_a_false_hector_on_account_of_distinct_predications[where roscius=actor and hector=hector and depicts=portrays and genuineActor=trueActor, OF assms] .

lemma the_gloss_on_jeremiah_supplies_an_idolatrous_opinion_without_an_essence_opposed_to_god:
  fixes idol :: "'kind"
    and signifiesFalseWorship opposedByOpinion contraryNature :: "'kind \<Rightarrow> bool"
  assumes "signifiesFalseWorship idol"
    "\<forall> x. signifiesFalseWorship x \<longrightarrow> opposedByOpinion x"
    "\<forall> x. \<not> contraryNature x"
  shows "opposedByOpinion idol \<and> \<not> (\<forall> x. opposedByOpinion x \<longrightarrow> contraryNature x)"
  using assms by auto

lemma contrary_opinions_can_judge_one_and_the_same_subject_in_opposite_ways:
  fixes subjectItem :: "'kind"
    and good bad :: "'kind \<Rightarrow> bool"
  assumes "good subjectItem"
    "\<forall> x. bad x \<longrightarrow> \<not> good x"
  shows "\<not> (\<not> good subjectItem) \<and> \<not> bad subjectItem"
  using assms by auto

lemma negation_privation_and_a_positive_contrary_impose_different_conditions_on_the_subject:
  fixes stone animal darkObject :: "'kind"
    and sees naturallySighted black colored :: "'kind \<Rightarrow> bool"
  assumes "\<not> sees stone \<and> \<not> naturallySighted stone"
    "naturallySighted animal \<and> \<not> sees animal"
    "black darkObject"
    "\<forall> x. black x \<longrightarrow> colored x"
  shows "(\<not> sees stone \<and> \<not> (naturallySighted stone \<and> \<not> sees stone)) \<and> (naturallySighted animal \<and> \<not> sees animal) \<and> black darkObject \<and> colored darkObject"
  using assms by auto

lemma agreement_and_disagreement_require_a_positive_apprehension_but_an_unjudged_case_has_neither:
  fixes apprehends agrees :: "'kind \<Rightarrow> bool"
  assumes "\<exists> x. \<not> apprehends x"
  shows "(\<forall> x. (apprehends x \<and> \<not> agrees x) \<longrightarrow> \<not> (apprehends x \<and> agrees x)) \<and> (\<exists> x. \<not> (apprehends x \<and> agrees x) \<and> \<not> (apprehends x \<and> \<not> agrees x))"
  using falsity_requires_a_positive_apprehension[where apprehends=apprehends and agrees=agrees, OF assms] .

lemma an_actual_affirmation_and_an_actual_denial_can_conflict_about_one_fully_specified_attribute:
  fixes thing :: "'kind"
    and holds trueAffirmation falseDenial :: "'kind \<Rightarrow> bool"
  assumes "holds thing"
    "\<forall> x. trueAffirmation x \<longleftrightarrow> holds x"
    "\<forall> x. falseDenial x \<longleftrightarrow> holds x"
  shows "trueAffirmation thing \<and> falseDenial thing"
  using assms by auto

lemma a_false_judgment_presupposes_a_real_subject_without_presupposing_the_opposite_true_judgment:
  fixes act :: "'kind"
    and actual trueThing falseJudgment trueJudgment :: "'kind \<Rightarrow> bool"
  assumes "falseJudgment act"
    "\<forall> x. falseJudgment x \<longrightarrow> actual x"
    "\<forall> x. actual x \<longrightarrow> trueThing x"
    "\<forall> x. falseJudgment x \<longrightarrow> \<not> trueJudgment x"
  shows "actual act \<and> trueThing act \<and> \<not> trueJudgment act"
  using assms by auto

lemma false_worship_opposes_the_true_human_judgment_of_unity_without_introducing_falsity_into_the_divine_intellect:
  fixes human god :: "'person"
    and idolClaim :: "'kind"
    and assents :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and falseClaim :: "'kind \<Rightarrow> bool"
  assumes "assents human idolClaim \<and> falseClaim idolClaim"
    "\<forall> p. assents god p \<longrightarrow> \<not> falseClaim p"
  shows "assents human idolClaim \<and> \<not> assents god idolClaim \<and> human \<noteq> god"
  using assms by auto

end
