theory Aquinas_PaulsPartialKnowledgeJeromesInvitationAndTheHabitThatRemains
  imports Aquinas_TheFiveBrothersAndTheFourGroundsOfIndividualKnowledge
begin

lemma pauls_cessation_of_what_is_partial_does_not_by_itself_identify_the_habit_as_that_which_ceases:
  fixes partialAct habit :: "'item"
    and passes retained :: "'item \<Rightarrow> bool"
  assumes "passes partialAct"
    "retained habit"
    "\<forall> x. retained x \<longrightarrow> \<not> passes x"
  shows "partialAct \<noteq> habit \<and> \<not> (passes partialAct \<longrightarrow> passes habit)"
  using assms by blast

lemma the_educational_advantage_of_a_less_virtuous_person_reverses_the_order_of_glory_only_if_the_comparison_transfers:
  fixes scholar better :: "'person"
    and virtue learning :: "'person \<Rightarrow> nat"
  assumes "virtue scholar < virtue better"
    "learning better < learning scholar"
  shows "scholar \<noteq> better \<and> \<not> (\<forall> x y. learning x < learning y \<longrightarrow> virtue x \<le> virtue y)"
  using assms by (metis less_irrefl not_less)

lemma excluding_two_forms_of_one_kind_in_one_subject_requires_the_acquired_and_received_forms_to_have_the_same_kind:
  fixes acquired given :: "'form"
    and bearer :: "'form \<Rightarrow> 'subject"
    and kindOf :: "'form \<Rightarrow> 'kind"
  assumes "bearer acquired = bearer given"
    "kindOf acquired \<noteq> kindOf given"
  shows "(bearer acquired = bearer given \<and> acquired \<noteq> given) \<and> \<not> (bearer acquired = bearer given \<and> kindOf acquired = kindOf given)"
  using assms by blast

lemma a_more_extensive_change_in_the_body_need_not_destroy_a_disposition_residing_in_an_incorruptible_subject:
  fixes illness death :: "'change"
    and bodilySeverity :: "'change \<Rightarrow> nat"
    and impairsSense destroysIntellectualHabit :: "'change \<Rightarrow> bool"
  assumes "bodilySeverity illness < bodilySeverity death"
    "impairsSense illness"
    "\<not> destroysIntellectualHabit death"
  shows "\<not> (\<forall> x y. bodilySeverity x < bodilySeverity y \<longrightarrow> impairsSense x \<longrightarrow> destroysIntellectualHabit y)"
  using assms by blast

lemma jeromes_invitation_to_learn_what_endures_requires_only_some_enduring_learning_for_its_practical_force:
  fixes scripture bodilySkill :: "'subject"
    and learned persists :: "'subject \<Rightarrow> bool"
  assumes "learned scripture \<and> learned bodilySkill"
    "persists scripture \<and> \<not> persists bodilySkill"
  shows "(\<exists> x. learned x \<and> persists x) \<and> \<not> (\<forall> x. learned x \<longrightarrow> persists x) \<and> scripture \<noteq> bodilySkill"
  using assms by blast

lemma practice_can_dispose_both_the_intellect_and_the_image_using_faculties_without_making_their_fates_identical:
  fixes intellectual sensory :: "'component"
    and trained remains bodily :: "'component \<Rightarrow> bool"
  assumes "trained intellectual \<and> trained sensory"
    "bodily sensory"
    "\<forall> c. bodily c \<longrightarrow> \<not> remains c"
    "remains intellectual"
  shows "(trained intellectual \<and> remains intellectual) \<and> (trained sensory \<and> \<not> remains sensory) \<and> intellectual \<noteq> sensory"
  using assms by blast

lemma the_lack_of_a_contrary_and_the_survival_of_the_intellectual_subject_exclude_both_ways_of_losing_the_habit:
  fixes science :: "'component"
    and inIntellect subjectLost contrary lost :: "'component \<Rightarrow> bool"
  assumes "inIntellect science"
    "\<forall> c. inIntellect c \<longrightarrow> \<not> subjectLost c"
    "\<forall> c. lost c \<longrightarrow> subjectLost c \<or> contrary c"
    "\<not> contrary science"
  shows "\<not> subjectLost science \<and> \<not> contrary science \<and> \<not> lost science"
  using the_intellectual_component_of_science_survives_separation[where habit=science and inIntellect=inIntellect and losesSubject=subjectLost and destroyedByContrary=contrary and lost=lost, OF assms] assms(1,2,4) by blast

lemma false_reasoning_can_overturn_a_true_judgment_without_providing_a_contrary_to_a_simply_apprehended_essence:
  fixes before after :: "'stage"
    and graspsTerms assentsTruth assentsOpposite :: "'stage \<Rightarrow> bool"
  assumes "graspsTerms before \<and> graspsTerms after"
    "assentsTruth before"
    "assentsOpposite after"
    "\<forall> t. assentsOpposite t \<longrightarrow> \<not> assentsTruth t"
  shows "(assentsTruth before \<and> \<not> assentsTruth after) \<and> graspsTerms after \<and> \<not> (\<forall> t. graspsTerms t \<longrightarrow> assentsTruth t)"
  using assms by blast

lemma the_transition_from_partial_to_fuller_exercise_can_leave_a_disposition_present_on_both_occasions:
  fixes now thenState :: "'stage"
    and hasHabit partialAct :: "'stage \<Rightarrow> bool"
  assumes "hasHabit now \<and> hasHabit thenState"
    "partialAct now \<and> \<not> partialAct thenState"
  shows "(hasHabit thenState \<and> \<not> partialAct thenState) \<and> now \<noteq> thenState \<and> \<not> (\<forall> t. hasHabit t \<longrightarrow> partialAct t)"
  using assms by blast

lemma being_taller_or_more_learned_in_one_discipline_can_leave_the_more_virtuous_person_higher_in_a_different_respect:
  fixes first second :: "'person"
    and height science principal :: "'person \<Rightarrow> nat"
  assumes "height second < height first"
    "science second < science first"
    "principal first < principal second"
  shows "\<not> (\<forall> x y. height x < height y \<longrightarrow> principal x \<le> principal y) \<and> \<not> (\<forall> x y. science x < science y \<longrightarrow> principal x \<le> principal y)"
  using assms by (meson not_less)

lemma two_sources_of_knowledge_can_concern_the_same_object_without_being_sciences_of_one_account:
  fixes acquired given :: "'form"
    and object :: "'form \<Rightarrow> 'object"
    and mode :: "'form \<Rightarrow> 'route"
  assumes "object acquired = object given"
    "mode acquired \<noteq> mode given"
  shows "acquired \<noteq> given \<and> \<not> (\<forall> x y. object x = object y \<longrightarrow> mode x = mode y)"
  using assms by blast

lemma the_known_vulnerability_of_the_sensory_assistance_to_illness_does_not_locate_the_formal_habit_in_that_organ:
  fixes illness :: "'stage"
    and intellectualHabit sensoryReady canExercise :: "'stage \<Rightarrow> bool"
  assumes "intellectualHabit illness"
    "\<not> sensoryReady illness"
    "\<forall> t. canExercise t \<longrightarrow> sensoryReady t"
  shows "(intellectualHabit illness \<and> \<not> canExercise illness) \<and> \<not> (\<forall> t. intellectualHabit t \<longrightarrow> canExercise t)"
  using assms by blast

end
