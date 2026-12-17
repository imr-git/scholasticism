theory Aquinas_TheBuriedStoneAndTheTruthOfJudgment
  imports Aquinas_TheScopeOfExemplaryAndCognitiveIdeas
begin

lemma a_genuine_buried_stone_refutes_actual_observation_as_a_condition_of_genuineness:
  fixes stone :: "'kind"
    and genuine :: "'kind \<Rightarrow> bool"
    and sees couldSee :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "genuine stone \<and> (\<forall> p. \<not> sees p stone)"
  shows "\<not> (\<forall> x. genuine x \<longrightarrow> (\<exists> p. sees p x)) \<and> ((\<forall> p x. \<not> couldSee p x) \<longrightarrow> \<not> (\<forall> x. genuine x \<longrightarrow> (\<exists> p. couldSee p x)))"
  using assms by auto

lemma reasons_rejoinder_exposes_the_cost_of_identifying_every_existent_with_a_true_item:
  fixes existsInWorld genuine falseInSameRespect :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. existsInWorld x \<longrightarrow> genuine x"
    "\<forall> x. falseInSameRespect x \<longrightarrow> \<not> genuine x"
  shows "\<not> (\<exists> x. existsInWorld x \<and> falseInSameRespect x)"
  using assms by auto

lemma two_conflicting_opinions_refute_the_unrestricted_truth_of_every_appearance:
  fixes first second :: "'person"
    and claim denial :: "'kind"
    and appears :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and trueClaim :: "'kind \<Rightarrow> bool"
  assumes "appears first claim \<and> appears second denial"
    "trueClaim claim \<longrightarrow> \<not> trueClaim denial"
  shows "\<not> (\<forall> p q. appears p q \<longrightarrow> trueClaim q)"
  using assms by auto

lemma the_argument_from_causal_priority_needs_the_cause_to_bear_the_same_perfection:
  fixes fact statement :: "'kind"
    and grounds trueItem :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and priorAsTrue :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "grounds fact statement"
    "\<forall> x y. grounds x y \<longrightarrow> trueItem x y"
    "\<forall> x y. trueItem x y \<longrightarrow> priorAsTrue x y"
  shows "priorAsTrue fact statement"
  using assms by auto

lemma truth_in_the_sense_of_combining_or_separating_requires_a_subject_that_judges:
  fixes externalObject :: "'kind"
    and judges truthOfJudgment :: "'kind \<Rightarrow> bool"
  assumes "\<forall> x. truthOfJudgment x \<longrightarrow> judges x"
    "\<not> judges externalObject"
  shows "\<not> truthOfJudgment externalObject"
  using assms by auto

lemma a_desired_object_and_a_known_object_have_their_respective_termini_in_different_subjects:
  fixes knower objectOfDesire :: "'kind"
    and endOfDesire endOfKnowledge :: "'kind"
    and goodAt trueAt :: "'kind \<Rightarrow> bool"
  assumes "endOfDesire = objectOfDesire"
    "endOfKnowledge = knower"
    "goodAt endOfDesire \<and> trueAt endOfKnowledge"
    "knower \<noteq> objectOfDesire"
  shows "goodAt objectOfDesire \<and> trueAt knower \<and> endOfKnowledge \<noteq> endOfDesire"
  using assms by auto

lemma a_house_is_measured_by_the_builders_concept_even_when_a_spectator_also_knows_it:
  fixes house :: "'person"
    and builder spectator :: "'kind"
    and originates conforms trueRelative observed :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "originates house builder"
    "\<forall> x i. originates x i \<longrightarrow> conforms x i \<longrightarrow> trueRelative x i"
    "conforms house builder"
    "\<not> originates house spectator"
    "observed house spectator"
  shows "trueRelative house builder \<and> observed house spectator \<and> \<not> originates house spectator"
  using truth_of_a_work_through_its_principal_intellect[where work=house and maker=builder and spectator=spectator and originates=originates and conforms=conforms and trueRelative=trueRelative, OF assms(1-4)] assms(5) by blast

lemma manifesting_a_principle_and_exactly_resembling_it_have_distinguishable_conditions:
  fixes word copyItem firstPrinciple :: "'kind"
    and resemblesExactly resembles showsAsItIs :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "resemblesExactly word firstPrinciple"
    "\<forall> x y. resemblesExactly x y \<longrightarrow> showsAsItIs x y"
    "resembles copyItem firstPrinciple \<and> \<not> resemblesExactly copyItem firstPrinciple"
  shows "showsAsItIs word firstPrinciple \<and> \<not> (\<forall> x. resembles x firstPrinciple \<longrightarrow> resemblesExactly x firstPrinciple)"
  using assms by auto

lemma hilarys_natural_title_for_the_son_preserves_the_force_of_calling_him_true_god:
  fixes moses word :: "'person"
    and titled natural bestowed bornOfDivineNature genuinelyGod :: "'person \<Rightarrow> bool"
  assumes "titled moses \<and> titled word"
    "bestowed moses"
    "\<forall> x. bestowed x \<longrightarrow> \<not> natural x"
    "bornOfDivineNature word"
    "\<forall> x. bornOfDivineNature x \<longrightarrow> natural x"
    "\<forall> x. titled x \<longrightarrow> natural x \<longrightarrow> genuinelyGod x"
  shows "genuinelyGod word \<and> \<not> natural moses"
  using the_conferred_title_of_moses_and_the_words_natural_title_have_different_grounds[where moses=moses and word=word and titled=titled and natural=natural and bestowed=bestowed and bornOfDivineNature=bornOfDivineNature, OF assms(1-5)] assms(6) by blast

lemma conformity_to_a_measure_unites_distinct_accounts_of_rectitude_determinate_being_and_cognition:
  fixes artifact judgmentCase :: "'kind"
    and received required :: "'kind \<Rightarrow> 'kind"
    and trueAsWork trueAsJudgment :: "'kind \<Rightarrow> bool"
  assumes "received artifact = required artifact"
    "received judgmentCase = required judgmentCase"
    "\<forall> x. received x = required x \<longrightarrow> x = artifact \<longrightarrow> trueAsWork x"
    "\<forall> x. received x = required x \<longrightarrow> x = judgmentCase \<longrightarrow> trueAsJudgment x"
  shows "trueAsWork artifact \<and> trueAsJudgment judgmentCase"
  using assms by auto

lemma changing_a_human_observation_does_not_change_what_makes_an_unseen_stone_genuine:
  fixes seenState unseenState :: "'kind"
    and naturalForm :: "'kind \<Rightarrow> 'kind"
    and genuine observed :: "'kind \<Rightarrow> bool"
  assumes "naturalForm seenState = naturalForm unseenState"
    "\<forall> x y. naturalForm x = naturalForm y \<longrightarrow> (genuine x \<longleftrightarrow> genuine y)"
    "observed seenState \<and> \<not> observed unseenState"
    "genuine seenState"
  shows "genuine unseenState \<and> \<not> (\<forall> x. genuine x \<longrightarrow> observed x)"
  proof -
  have same: "genuine seenState \<longleftrightarrow> genuine unseenState" using assms(2)[rule_format, of seenState unseenState] assms(1) by blast
  show ?thesis using same assms(3,4) by blast
qed

lemma one_divine_measure_can_decide_between_conflicting_human_estimates:
  fixes firstEstimate secondEstimate divineMeasure :: "'kind"
  assumes "firstEstimate \<noteq> secondEstimate"
  shows "\<not> (firstEstimate = divineMeasure \<and> secondEstimate = divineMeasure)"
  using assms by auto

lemma a_medicines_causal_power_does_not_require_it_to_possess_health_as_an_animal_does:
  fixes medicine animal fact judgmentCase :: "'kind"
    and producesHealth groundsJudgment :: "'kind \<Rightarrow> 'kind \<Rightarrow> bool"
    and healthy subjectOfTrueJudgment :: "'kind \<Rightarrow> bool"
  assumes "producesHealth medicine animal \<and> healthy animal \<and> \<not> healthy medicine"
    "groundsJudgment fact judgmentCase \<and> subjectOfTrueJudgment judgmentCase \<and> \<not> subjectOfTrueJudgment fact"
  shows "\<not> (\<forall> x y. producesHealth x y \<longrightarrow> healthy y \<longrightarrow> healthy x) \<and> \<not> (\<forall> x y. groundsJudgment x y \<longrightarrow> subjectOfTrueJudgment y \<longrightarrow> subjectOfTrueJudgment x)"
  using assms by auto

lemma proper_sensation_and_simple_apprehension_supply_counterexamples_under_the_broader_use_of_true:
  fixes seeing apprehending :: "'kind"
    and properLikeness accurate combines :: "'kind \<Rightarrow> bool"
  assumes "properLikeness seeing \<and> properLikeness apprehending"
    "\<not> combines seeing \<and> \<not> combines apprehending"
    "\<forall> x. properLikeness x \<longrightarrow> accurate x"
  shows "(accurate seeing \<and> \<not> combines seeing) \<and> accurate apprehending \<and> \<not> combines apprehending"
  using assms by auto

lemma bare_correspondence_can_hold_before_any_predication_is_made:
  fixes simpleAct :: "'kind"
    and represented actual :: "'kind \<Rightarrow> 'kind"
    and combines broadlyTrue :: "'kind \<Rightarrow> bool"
  assumes "represented simpleAct = actual simpleAct"
    "\<not> combines simpleAct"
    "\<forall> x. represented x = actual x \<longrightarrow> broadlyTrue x"
  shows "\<not> (\<forall> x. broadlyTrue x \<longrightarrow> combines x)"
  using assms by auto

lemma isaacs_distinction_between_what_is_so_and_how_an_assertion_is_confirmed_leaves_room_for_unexamined_truth:
  fixes claim :: "'kind"
    and represented actual :: "'kind \<Rightarrow> 'kind"
    and senseGround intellectualGround confirmed :: "'kind \<Rightarrow> bool"
  assumes "represented claim = actual claim"
    "\<not> senseGround claim \<and> \<not> intellectualGround claim"
    "\<forall> x. confirmed x \<longleftrightarrow> senseGround x \<or> intellectualGround x"
  shows "represented claim = actual claim \<and> \<not> confirmed claim"
  using assms by auto

lemma a_simple_apprehension_lacks_truth_in_the_specific_sense_requiring_a_composite_judgment:
  fixes insight :: "'kind"
    and exactLikeness combines assertsTruth :: "'kind \<Rightarrow> bool"
  assumes "exactLikeness insight \<and> \<not> combines insight"
    "\<forall> x. assertsTruth x \<longrightarrow> combines x"
  shows "exactLikeness insight \<and> \<not> assertsTruth insight"
  using assms by auto

lemma the_eye_can_receive_a_likeness_while_the_intellect_can_recognize_its_own_conformity:
  fixes judger eye :: "'kind"
    and composes compares recognizes hasLikeness :: "'kind \<Rightarrow> bool"
  assumes "composes judger"
    "\<forall> x. composes x \<longrightarrow> compares x"
    "\<forall> x. recognizes x \<longleftrightarrow> compares x"
    "\<not> compares eye"
    "hasLikeness eye"
  shows "recognizes judger \<and> hasLikeness eye \<and> \<not> recognizes eye"
  using judgment_can_recognize_its_conformity[where judger=judger and sensor=eye and composes=composes and compares=compares and recognizes=recognizes, OF assms(1-4)] assms(5) by blast

lemma true_affirmation_and_true_denial_require_opposite_conditions_on_the_same_predicate:
  fixes subject :: "'person"
    and feature :: "'kind"
    and holds correctAffirmation correctDenial :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "\<forall> x f. correctAffirmation x f \<longleftrightarrow> holds x f"
    "\<forall> x f. correctDenial x f \<longleftrightarrow> \<not> holds x f"
  shows "\<not> (correctAffirmation subject feature \<and> correctDenial subject feature)"
  using assms by auto

end
