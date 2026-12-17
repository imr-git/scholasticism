theory Aquinas_SocratesIsWhiteAndTheCompositionOfIntellectualJudgment
  imports Aquinas_ASingleComparisonAndTheSeveralObjectsItReaches
begin

lemma subject_and_predicate_can_be_reached_together_under_one_relation_without_two_independent_acts_of_attention:
  fixes affirmation :: "'act"
    and subject predicateTerm :: "'object"
    and compares :: "'act \<Rightarrow> 'object \<Rightarrow> 'object \<Rightarrow> bool"
    and hasTerm :: "'act \<Rightarrow> 'object \<Rightarrow> bool"
  assumes "compares affirmation subject predicateTerm"
    "\<forall> j x y. compares j x y \<longrightarrow> hasTerm j x \<and> hasTerm j y"
    "subject \<noteq> predicateTerm"
  shows "(hasTerm affirmation subject \<and> hasTerm affirmation predicateTerm) \<and> (\<exists> j x y. x \<noteq> y \<and> hasTerm j x \<and> hasTerm j y)"
  proof -
  note h = a_judgment_of_difference_requires_access_to_both_terms_in_the_act_which_compares_them[where judgmentAct=affirmation and sweet=subject and white=predicateTerm and compares=compares and hasTerm=hasTerm, OF assms]
  show ?thesis using h assms by blast
qed

lemma a_tense_distinction_can_change_the_truth_of_a_judgment_while_the_nature_under_which_it_is_made_stays_the_same:
  fixes earlier now :: "'time"
    and sits :: "'time \<Rightarrow> bool"
    and natureCode :: "'time \<Rightarrow> nat"
  assumes "sits earlier \<and> \<not> sits now"
    "natureCode earlier = natureCode now"
  shows "earlier \<noteq> now \<and> \<not> (\<forall> s t. natureCode s = natureCode t \<longrightarrow> (sits s \<longleftrightarrow> sits t))"
  using assms by blast

lemma a_single_bearer_can_satisfy_both_subject_and_predicate_under_distinct_accounts:
  fixes socrates horse :: "'being"
    and human animal :: "'being \<Rightarrow> bool"
  assumes "human socrates"
    "\<forall> x. human x \<longrightarrow> animal x"
    "animal horse \<and> \<not> human horse"
  shows "(human socrates \<and> animal socrates) \<and> \<not> (\<forall> x. human x \<longleftrightarrow> animal x)"
  using assms by blast

lemma affirmative_and_negative_speech_supply_two_sorts_of_intellectual_content_when_they_express_the_speakers_judgments:
  fixes yes no :: "'speech"
    and positive negative :: "'content"
    and expresses :: "'speech \<Rightarrow> 'content \<Rightarrow> bool"
    and thought :: "'content \<Rightarrow> bool"
  assumes "expresses yes positive \<and> expresses no negative"
    "\<forall> s c. expresses s c \<longrightarrow> thought c"
    "positive \<noteq> negative"
  shows "(thought positive \<and> thought negative) \<and> (\<exists> p n. p \<noteq> n \<and> thought p \<and> thought n)"
  using assms by blast

lemma a_property_acquired_after_the_initial_grasp_of_an_essence_must_be_related_to_that_subject_to_complete_its_knowledge:
  fixes subject property :: "'content"
    and early late :: "'stage"
    and grasps :: "'stage \<Rightarrow> 'content \<Rightarrow> bool"
    and unites completes :: "'content \<Rightarrow> 'content \<Rightarrow> bool"
  assumes "grasps early subject"
    "grasps late property"
    "\<forall> x y. grasps early x \<longrightarrow> grasps late y \<longrightarrow> completes x y \<longrightarrow> unites x y"
    "completes subject property"
    "\<not> grasps early property"
  shows "unites subject property \<and> early \<noteq> late \<and> (grasps early subject \<and> \<not> grasps early property)"
  proof -
  note h = successive_apprehension_requires_judgment_to_join_what_is_learned[where subject=subject and property=property and first=early and later=late and grasps=grasps and judgesTogether=unites and completesKnowledge=completes, OF assms(1-4)]
  show ?thesis using h assms by blast
qed

lemma knowing_the_content_of_a_composition_does_not_necessarily_mean_reaching_it_by_putting_two_prior_thoughts_together:
  fixes thing :: "'object"
    and properAccount :: "'form"
    and seesEssence :: "'object \<Rightarrow> 'form \<Rightarrow> bool"
    and determinesComplex :: "'form \<Rightarrow> 'object \<Rightarrow> bool"
    and immediate takesSteps :: "'object \<Rightarrow> bool"
  assumes "seesEssence thing properAccount"
    "determinesComplex properAccount thing"
    "\<forall> x f. seesEssence x f \<longrightarrow> determinesComplex f x \<longrightarrow> immediate x"
    "\<forall> x. immediate x \<longrightarrow> \<not> takesSteps x"
  shows "(immediate thing \<and> \<not> takesSteps thing) \<and> \<not> (\<forall> x f. seesEssence x f \<longrightarrow> determinesComplex f x \<longrightarrow> takesSteps x)"
  proof -
  note h = simple_intuition_of_complex_truths[where thing=thing and properAccount=properAccount and seesEssence=seesEssence and determinesComplex=determinesComplex and knownWithoutComposition=immediate, OF assms(1-3)]
  show ?thesis using h assms by blast
qed

lemma affirmation_and_denial_can_assign_opposed_results_to_the_same_comparison_without_increasing_the_number_of_terms:
  fixes denial :: "'judgment"
    and subject predicateTerm :: "'item"
    and compares rejects :: "'judgment \<Rightarrow> 'item \<Rightarrow> 'item \<Rightarrow> bool"
    and attends :: "'judgment \<Rightarrow> 'item \<Rightarrow> bool"
  assumes "rejects denial subject predicateTerm"
    "\<forall> j x y. rejects j x y \<longrightarrow> compares j x y"
    "\<forall> j x y. compares j x y \<longrightarrow> attends j x \<and> attends j y"
  shows "(attends denial subject \<and> attends denial predicateTerm) \<and> compares denial subject predicateTerm"
  using assms by blast

lemma the_reference_to_a_dated_particular_can_qualify_a_judgment_whose_universal_species_was_abstracted:
  fixes learner :: "'mind"
    and nature :: "'content"
    and understands particular usesImage abstracted datedJudgment :: "'mind \<Rightarrow> 'content \<Rightarrow> bool"
  assumes "understands learner nature"
    "\<forall> x f. understands x f \<longrightarrow> particular x f"
    "\<forall> x f. particular x f \<longrightarrow> usesImage x f"
    "abstracted learner nature"
    "\<forall> x f. usesImage x f \<longrightarrow> datedJudgment x f"
  shows "(abstracted learner nature \<and> usesImage learner nature) \<and> datedJudgment learner nature"
  proof -
  note h = abstraction_concerning_a_universal_and_an_exercise_of_thought_returning_to_its_particular_can_belong_to_one_act[where learner=learner and nature=nature and understands=understands and inParticular=particular and usesImage=usesImage and hasAbstracted=abstracted, OF assms(1-4)]
  show ?thesis using h assms by blast
qed

lemma socrates_can_be_the_white_man_without_the_subject_being_numerically_identical_with_whiteness:
  fixes socrates whiteness :: "'being"
    and human quality :: "'being \<Rightarrow> bool"
    and has :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and white :: "'being \<Rightarrow> bool"
  assumes "human socrates \<and> \<not> quality socrates"
    "quality whiteness \<and> has socrates whiteness"
    "\<forall> x. has x whiteness \<longrightarrow> white x"
  shows "(human socrates \<and> white socrates) \<and> socrates \<noteq> whiteness \<and> \<not> (\<forall> x. white x \<longrightarrow> x = whiteness)"
  using assms by blast

lemma animal_rational_human_and_this_human_can_all_be_said_of_socrates_on_distinct_grounds:
  fixes socrates horse :: "'being"
    and sensitive rational human :: "'being \<Rightarrow> bool"
  assumes "sensitive socrates \<and> rational socrates"
    "\<forall> x. human x \<longleftrightarrow> sensitive x \<and> rational x"
    "sensitive horse \<and> \<not> rational horse"
  shows "(sensitive socrates \<and> rational socrates \<and> human socrates) \<and> \<not> (\<forall> x. sensitive x \<longrightarrow> human x) \<and> socrates \<noteq> horse"
  using assms by blast

end
