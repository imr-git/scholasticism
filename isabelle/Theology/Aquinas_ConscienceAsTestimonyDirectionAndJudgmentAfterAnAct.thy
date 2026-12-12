theory Aquinas_ConscienceAsTestimonyDirectionAndJudgmentAfterAnAct
  imports Aquinas_NaturalPracticalPrinciplesAndTheHabitCalledSynderesis
begin

lemma a_moral_guide_can_accuse_the_soul_it_guides_without_itself_being_the_subject_of_the_fault:
  fixes guide soul :: "'person"
    and fault :: "'kind"
    and accuses :: "'person \<Rightarrow> 'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and guilty :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "accuses guide soul fault"
    "guilty soul fault"
    "\<not> guilty guide fault"
  shows "(guide \<noteq> soul \<and> accuses guide soul fault) \<and> \<not> (\<forall> p q k. accuses p q k \<longrightarrow> guilty q k \<longrightarrow> guilty p k)"
  using assms by metis

lemma calling_conscience_defiled_entails_that_it_is_a_faculty_only_if_the_term_places_the_fault_in_its_subject:
  fixes conscience :: "'kind"
    and calledDefiled bearsFault power :: "'kind \<Rightarrow> bool"
  assumes "calledDefiled conscience"
    "\<forall> k. calledDefiled k \<longrightarrow> bearsFault k"
    "\<forall> k. bearsFault k \<longrightarrow> power k"
  shows "bearsFault conscience \<and> power conscience"
  using assms by blast

lemma eliminating_act_and_habit_from_the_three_options_depends_on_two_independent_exclusions:
  fixes actCase habitCase facultyCase :: "bool"
  assumes "actCase \<or> habitCase \<or> facultyCase"
    "\<not> actCase \<and> \<not> habitCase"
  shows "facultyCase"
  using assms by blast

lemma setting_aside_a_specific_erroneous_judgment_is_compatible_with_retaining_the_power_to_judge:
  fixes first later :: "'person"
    and dictate :: "'kind"
    and holds :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and hasPower :: "'person \<Rightarrow> bool"
  assumes "holds first dictate"
    "\<not> holds later dictate"
    "hasPower first \<and> hasPower later"
  shows "(first \<noteq> later \<and> hasPower later \<and> \<not> holds later dictate) \<and> \<not> (\<forall> t. hasPower t \<longrightarrow> holds t dictate)"
  using assms by metis

lemma using_knowledge_to_reach_a_determinate_judgment_about_ones_own_action_is_an_exercise_of_knowing:
  fixes conscience :: "'person"
    and deed :: "'kind"
    and applies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and operation faculty :: "'person \<Rightarrow> bool"
  assumes "applies conscience deed"
    "\<forall> j d. applies j d \<longrightarrow> operation j"
    "\<forall> j. operation j \<longrightarrow> \<not> faculty j"
  shows "(operation conscience \<and> \<not> faculty conscience) \<and> (\<exists> d. applies conscience d)"
  proof -
  note h = conscience_applies_knowledge_to_an_individual_deed[where conscience=conscience and act=deed and applies=applies and operation=operation and faculty=faculty, OF assms]
  show ?thesis using h assms by blast
qed

lemma knowledge_of_one_own_previous_words_can_bear_witness_before_any_new_verdict_on_their_morality:
  fixes speaker :: "'person"
    and curse :: "'kind"
    and did remembers testifies :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "did speaker curse"
    "remembers speaker curse"
    "\<forall> p d. did p d \<longrightarrow> remembers p d \<longrightarrow> testifies p d"
  shows "testifies speaker curse \<and> (\<exists> d. did speaker d \<and> remembers speaker d)"
  using assms by blast

lemma a_prospective_judgment_can_bind_a_person_about_an_act_that_has_yet_to_be_done:
  fixes judge :: "'person"
    and course :: "'kind"
    and required performed :: "'kind \<Rightarrow> bool"
    and applies binds :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "required course"
    "applies judge course"
    "\<forall> p d. required d \<longrightarrow> applies p d \<longrightarrow> binds p d"
    "\<not> performed course"
  shows "(binds judge course \<and> \<not> performed course) \<and> \<not> (\<forall> p d. binds p d \<longrightarrow> performed d)"
  using assms by blast

lemma opposed_retrospective_verdicts_can_apply_one_standard_to_two_completed_actions:
  fixes right wrong :: "'kind"
    and performed accords excused accused :: "'kind \<Rightarrow> bool"
  assumes "performed right \<and> performed wrong"
    "accords right \<and> \<not> accords wrong"
    "\<forall> d. performed d \<longrightarrow> accords d \<longrightarrow> excused d"
    "\<forall> d. performed d \<longrightarrow> \<not> accords d \<longrightarrow> accused d"
  shows "(excused right \<and> accused wrong \<and> right \<noteq> wrong) \<and> \<not> (\<forall> x y. performed x \<longrightarrow> performed y \<longrightarrow> (accords x \<longleftrightarrow> accords y))"
  using assms by metis

lemma basils_natural_criterion_can_be_present_while_the_person_passes_a_crooked_verdict_on_a_particular_choice:
  fixes upright erring :: "'person"
    and criterion judgesStraight favorsVirtue favorsVice :: "'person \<Rightarrow> bool"
  assumes "criterion upright \<and> criterion erring"
    "favorsVirtue upright \<and> favorsVice erring"
    "\<forall> p. favorsVirtue p \<longrightarrow> judgesStraight p"
    "\<forall> p. favorsVice p \<longrightarrow> \<not> judgesStraight p"
  shows "(criterion upright \<and> judgesStraight upright \<and> criterion erring \<and> \<not> judgesStraight erring) \<and> \<not> (\<forall> p. criterion p \<longrightarrow> judgesStraight p)"
  using assms by blast

lemma the_law_of_the_mind_can_agree_with_a_precept_even_when_the_person_acts_against_it:
  fixes rule :: "'kind"
    and approves follows opposedAction :: "'kind \<Rightarrow> bool"
  assumes "approves rule"
    "opposedAction rule"
    "\<forall> x. opposedAction x \<longrightarrow> \<not> follows x"
  shows "(approves rule \<and> \<not> follows rule) \<and> \<not> (\<forall> x. approves x \<longrightarrow> follows x)"
  using assms by blast

lemma a_directive_issued_by_the_mind_can_be_named_from_the_mind_that_issues_it_without_becoming_the_mind:
  fixes mind :: "'person"
    and first second :: "'kind"
    and author :: "'kind \<Rightarrow> 'person"
    and namedFrom :: "'kind \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "author first = mind \<and> author second = mind"
    "first \<noteq> second"
    "\<forall> d. namedFrom d (author d)"
  shows "(namedFrom first mind \<and> namedFrom second mind) \<and> \<not> (\<forall> a b. author a = author b \<longrightarrow> a = b)"
  using assms by metis

lemma an_act_of_conscience_can_have_a_known_fault_as_its_content_while_the_person_bears_the_fault:
  fixes thinker :: "'person"
    and fault :: "'kind"
    and commits knows :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and faultOfKnowing :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
  assumes "commits thinker fault"
    "knows thinker fault"
    "\<not> faultOfKnowing thinker fault"
  shows "(commits thinker fault \<and> knows thinker fault \<and> \<not> faultOfKnowing thinker fault) \<and> \<not> (\<forall> p d. commits p d \<longrightarrow> knows p d \<longrightarrow> faultOfKnowing p d)"
  using assms by blast

lemma a_persisting_first_habit_can_support_two_further_habits_and_their_particular_judgments_without_continuous_exercise:
  fixes first second :: "'person"
    and root :: "'kind"
    and dependsOn :: "'person \<Rightarrow> 'kind \<Rightarrow> bool"
    and operates :: "'person \<Rightarrow> bool"
  assumes "dependsOn first root \<and> dependsOn second root"
    "first \<noteq> second"
    "\<not> operates first"
  shows "(\<exists> source. dependsOn first source \<and> dependsOn second source \<and> first \<noteq> second) \<and> \<not> (\<forall> h k. dependsOn h k \<longrightarrow> operates h)"
  using assms by blast

end
