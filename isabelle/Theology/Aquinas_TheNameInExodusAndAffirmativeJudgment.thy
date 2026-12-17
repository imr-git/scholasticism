theory Aquinas_TheNameInExodusAndAffirmativeJudgment
  imports Aquinas_DisagreementOverTheDivineName
begin

lemma communicability_disqualifies_he_who_is_only_on_a_uniqueness_criterion:
  fixes beingName natureName :: "'kind"
    and communicable mostProper :: "'kind \<Rightarrow> bool"
  assumes "communicable beingName \<and> \<not> communicable natureName"
    "\<forall> n. mostProper n \<longrightarrow> \<not> communicable n"
  shows "\<not> mostProper beingName \<and> \<not> communicable natureName"
  using assms by auto

lemma the_dionysian_priority_of_goodness_extends_to_an_unqualified_ranking_only_with_a_further_premise:
  fixes good beingName :: "'kind"
    and signifiesEveryProcession highestAsCause highestWithoutQualification :: "'kind \<Rightarrow> bool"
  assumes "signifiesEveryProcession good"
    "\<forall> n. signifiesEveryProcession n \<longrightarrow> highestAsCause n"
    "\<forall> n. highestAsCause n \<longrightarrow> highestWithoutQualification n"
    "highestWithoutQualification good \<longrightarrow> \<not> highestWithoutQualification beingName"
  shows "highestAsCause good \<and> \<not> highestWithoutQualification beingName"
  using assms by auto

lemma the_objection_from_created_effects_requires_the_meaning_to_include_a_relation_to_them:
  fixes beingName :: "'kind"
    and proper fromEffects meansRelation :: "'kind \<Rightarrow> bool"
  assumes "\<forall> n. proper n \<longrightarrow> fromEffects n"
    "\<forall> n. fromEffects n \<longrightarrow> meansRelation n"
    "\<not> meansRelation beingName"
  shows "\<not> proper beingName"
  using assms by auto

lemma the_commission_to_moses_supplies_an_authorized_answer_to_the_request_for_a_name:
  fixes givenName :: "'kind"
    and sentAsName authorizedAnswer :: "'kind \<Rightarrow> bool"
  assumes "sentAsName givenName"
    "\<forall> n. sentAsName n \<longrightarrow> authorizedAnswer n"
  shows "\<exists> n. sentAsName n \<and> authorizedAnswer n"
  using assms by auto

lemma the_three_grounds_for_the_name_are_essence_unrestricted_scope_and_present_signification:
  fixes god :: "'person"
    and expressionName :: "'kind"
    and signifies :: "'kind \<Rightarrow> 'person"
    and essence existence :: "'person \<Rightarrow> 'person"
    and restricts presentTense :: "'kind \<Rightarrow> bool"
    and hasPast hasFuture :: "'person \<Rightarrow> bool"
  assumes "signifies expressionName = existence god"
    "existence god = essence god"
    "\<not> restricts expressionName"
    "presentTense expressionName"
    "\<not> hasPast god \<and> \<not> hasFuture god"
  shows "signifies expressionName = essence god \<and> \<not> restricts expressionName \<and> presentTense expressionName \<and> \<not> hasPast god \<and> \<not> hasFuture god"
  using he_who_is_names_essence_under_existence[where god=god and name=expressionName and signifies=signifies and essence=essence and existence=existence and restricts=restricts and presentTense=presentTense, OF assms(1,2,3,4)] assms(5) by blast

lemma ranking_the_names_by_mode_and_by_designation_gives_different_orders:
  fixes beingName natureName fourLetters :: "'kind"
    and betterMode narrowerDesignation :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "betterMode beingName natureName"
    "narrowerDesignation fourLetters natureName \<and> narrowerDesignation natureName beingName"
    "\<forall> x y z. narrowerDesignation x y \<longrightarrow> narrowerDesignation y z \<longrightarrow> narrowerDesignation x z"
    "\<forall> x y. narrowerDesignation x y \<longrightarrow> \<not> narrowerDesignation y x"
  shows "betterMode beingName natureName \<and> narrowerDesignation fourLetters beingName \<and> \<not> narrowerDesignation beingName natureName"
  using assms(1,2) assms(3)[rule_format, of fourLetters natureName beingName] assms(4)[rule_format, of natureName beingName] by blast

lemma causal_goodness_presupposes_being_and_qualifies_the_priority_of_the_good:
  fixes agent :: "'kind"
    and goodAsCause isCause existsInReality :: "'kind \<Rightarrow> bool"
  assumes "goodAsCause agent"
    "\<forall> x. goodAsCause x \<longrightarrow> isCause x"
    "\<forall> x. isCause x \<longrightarrow> existsInReality x"
  shows "existsInReality agent \<and> (\<forall> x. \<not> existsInReality x \<longrightarrow> \<not> goodAsCause x)"
  using assms by auto

lemma a_name_drawn_from_a_perfection_of_effects_can_have_an_absolute_signification:
  fixes beingName createdExistence :: "'kind"
    and learnedFrom :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and isEffect expressesRelation :: "'kind \<Rightarrow> bool"
  assumes "learnedFrom beingName createdExistence"
    "isEffect createdExistence"
    "\<not> expressesRelation beingName"
  shows "\<not> (\<forall> n e. learnedFrom n e \<longrightarrow> isEffect e \<longrightarrow> expressesRelation n)"
  using assms by auto

lemma john_of_damascus_juxtaposes_goodness_and_being_without_a_temporal_sequence_in_god:
  fixes earlier :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and hasBeing hasGoodness :: "'kind \<Rightarrow> bool"
  assumes "\<forall> t. hasBeing t \<and> hasGoodness t"
  shows "\<not> (\<exists> s t. earlier s t \<and> hasBeing s \<and> \<not> hasGoodness s \<and> hasGoodness t)"
  using assms by auto

lemma the_dionysian_objection_reads_unfitness_of_expression_as_untruth_of_affirmation:
  fixes affirmativeAboutGod illFitting trueJudgment :: "'kind \<Rightarrow> bool"
  assumes "\<forall> p. affirmativeAboutGod p \<longrightarrow> illFitting p"
    "\<forall> p. illFitting p \<longrightarrow> \<not> trueJudgment p"
  shows "\<not> (\<exists> p. affirmativeAboutGod p \<and> trueJudgment p)"
  using assms by auto

lemma the_boethian_objection_moves_from_a_subject_of_inherence_to_a_subject_of_predication:
  fixes god :: "'kind"
    and simpleForm subjectOfInherence subjectOfAffirmation :: "'kind \<Rightarrow> bool"
  assumes "simpleForm god"
    "\<forall> x. simpleForm x \<longrightarrow> \<not> subjectOfInherence x"
    "\<forall> x. subjectOfAffirmation x \<longrightarrow> subjectOfInherence x"
  shows "\<not> subjectOfAffirmation god"
  using assms by auto

lemma the_third_objection_projects_the_composition_of_an_affirmative_judgment_into_its_object:
  fixes god :: "'kind"
    and affirmative composedJudgment trueJudgment :: "'kind \<Rightarrow> bool"
    and about :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and composedObject :: "'kind \<Rightarrow> bool"
  assumes "\<not> composedObject god"
    "\<forall> p. affirmative p \<longrightarrow> composedJudgment p"
    "\<forall> p x. about p x \<longrightarrow> composedJudgment p \<longrightarrow> trueJudgment p \<longrightarrow> composedObject x"
  shows "\<forall> p. about p god \<longrightarrow> affirmative p \<longrightarrow> \<not> trueJudgment p"
  using assms by auto

lemma the_affirmative_articles_of_faith_give_witnesses_to_true_judgments_about_god:
  fixes triune omnipotent :: "'kind"
    and belongsToFaith affirmative trueJudgment :: "'kind \<Rightarrow> bool"
  assumes "belongsToFaith triune \<and> belongsToFaith omnipotent"
    "affirmative triune \<and> affirmative omnipotent"
    "\<forall> p. belongsToFaith p \<longrightarrow> trueJudgment p"
  shows "(trueJudgment triune \<and> trueJudgment omnipotent) \<and> (\<exists> p. affirmative p \<and> trueJudgment p)"
  using assms by auto

lemma distinct_intellectual_roles_in_a_true_affirmation_do_not_multiply_the_referent:
  fixes god :: "'person"
    and subject predicate :: "'kind"
    and reference :: "'kind \<Rightarrow> 'person"
    and aspect :: "'kind \<Rightarrow> 'kind"
    and trueOf :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and simple :: "'person \<Rightarrow> bool"
  assumes "reference subject = god"
    "reference predicate = god"
    "aspect subject \<noteq> aspect predicate"
    "\<forall> s p. reference s = reference p \<longrightarrow> aspect s \<noteq> aspect p \<longrightarrow> trueOf p s"
    "simple god"
  shows "trueOf predicate subject \<and> simple (reference subject) \<and> reference subject = reference predicate \<and> aspect subject \<noteq> aspect predicate"
  using true_affirmation_of_one_simple_reality[where god=god and subject=subject and predicate=predicate and reference=reference and aspect=aspect and trueOf=trueOf, OF assms(1,2,3,4)] assms(1,2,5) by simp

lemma different_groundings_of_accidental_and_substantial_predication_can_share_one_individual:
  fixes individual :: "'person"
    and white human animal :: "'kind"
    and holds :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
    and whiteColour rational sensitive :: "'person \<Rightarrow> bool"
  assumes "whiteColour individual \<and> rational individual"
    "\<forall> x. whiteColour x \<longrightarrow> holds white x"
    "\<forall> x. rational x \<longrightarrow> holds human x"
    "\<forall> x. rational x \<longrightarrow> sensitive x"
    "\<forall> x. sensitive x \<longrightarrow> holds animal x"
  shows "\<exists> x. holds white x \<and> holds human x \<and> holds animal x"
  using assms by auto

lemma a_properly_signified_perfection_is_compatible_with_an_unfitting_creaturely_mode:
  fixes god :: "'person"
    and expressionName :: "'kind"
    and pureName creatureDerived :: "'kind \<Rightarrow> bool"
    and perfectionFits modeFits :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> n. pureName n \<longrightarrow> perfectionFits n god"
    "\<forall> n. pureName n \<longrightarrow> creatureDerived n"
    "\<forall> n. creatureDerived n \<longrightarrow> \<not> modeFits n god"
    "pureName expressionName"
  shows "perfectionFits expressionName god \<and> \<not> modeFits expressionName god"
  using perfection_and_mode_of_signifying[where god=god and simpleName=pureName and fromCreature=creatureDerived and thingFits=perfectionFits and modeFits=modeFits, OF assms(1,2,3)] assms(4) by blast

lemma a_subsistent_simple_form_can_be_a_grammatical_subject_without_receiving_an_inherent_form:
  fixes god :: "'kind"
    and apprehendedAsSubject grammaticalSubject simpleForm receivesForm :: "'kind \<Rightarrow> bool"
  assumes "apprehendedAsSubject god"
    "\<forall> x. apprehendedAsSubject x \<longrightarrow> grammaticalSubject x"
    "simpleForm god"
    "\<forall> x. simpleForm x \<longrightarrow> \<not> receivesForm x"
  shows "grammaticalSubject god \<and> \<not> (\<forall> x. grammaticalSubject x \<longrightarrow> receivesForm x)"
  using assms by auto

lemma immaterial_understanding_of_matter_refutes_projection_of_the_knowers_mode:
  fixes materialObject god :: "'kind"
    and understoodImmaterially immaterial judgedByComposition composed :: "'kind \<Rightarrow> bool"
  assumes "understoodImmaterially materialObject \<and> \<not> immaterial materialObject"
    "judgedByComposition god \<and> \<not> composed god"
  shows "\<not> (\<forall> x. understoodImmaterially x \<longrightarrow> immaterial x) \<and> \<not> (\<forall> x. judgedByComposition x \<longrightarrow> composed x)"
  using assms by auto

end
