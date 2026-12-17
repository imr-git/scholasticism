theory The_Grammarians_Error_And_The_Believers_Assent
  imports Moral_Virtue_Subjects Faith_As_Virtue
begin

datatype grammar_utterance = CorrectSpeech | Barbarism | Solecism

lemma a_trained_grammarian_can_commit_two_different_errors_without_losing_the_art:
  fixes trained wellSpoken :: "grammar_utterance \<Rightarrow> bool"
  defines t: "trained \<equiv> (\<lambda>u. True)" and w: "wellSpoken \<equiv> (\<lambda>u. u = CorrectSpeech)"
  shows "(\<forall>u. trained u) \<and> wellSpoken CorrectSpeech \<and> \<not> wellSpoken Barbarism \<and> \<not> wellSpoken Solecism \<and>
    Barbarism \<noteq> Solecism \<and> \<not> (\<forall>u. trained u \<longrightarrow> wellSpoken u)"
proof -
  have learner: "trained Solecism" and ability: "\<forall>u. trained u \<longrightarrow> trained u" and mistake: "\<not> wellSpoken Solecism"
    unfolding t w by simp_all
  have result: "trained Solecism \<and> \<not> (\<forall>u. trained u \<longrightarrow> wellSpoken u)"
    by (rule skill_grants_ability_without_guaranteeing_good_use[where trained=trained and canSpeakWell=trained and speaksWell=wellSpoken and grammarian=Solecism, OF learner ability mistake])
  then show ?thesis unfolding t w by simp
qed

lemma securing_right_use_entails_capacity_while_a_misused_art_meets_only_the_weaker_test:
  fixes actsFromJustice usesArt capable right :: "'t \<Rightarrow> bool"
  assumes exercise: "\<forall>t. right t \<longrightarrow> capable t" and justUse: "\<forall>t. actsFromJustice t \<longrightarrow> right t"
    and paid: "actsFromJustice payment" and training: "\<forall>t. usesArt t \<longrightarrow> capable t"
    and misuse: "usesArt error \<and> \<not> right error"
  shows "(\<forall>t. actsFromJustice t \<longrightarrow> capable t) \<and> (right payment \<and> capable payment) \<and>
    (capable error \<and> \<not> right error) \<and> payment \<noteq> error \<and> \<not> (\<forall>t. usesArt t \<longrightarrow> right t)"
  using exercise justUse paid training misuse by blast

datatype act_kind = Loving | Assenting

lemma even_when_every_good_exercise_depends_on_love_assenting_can_remain_another_operation:
  fixes requiresLove :: "act_kind \<Rightarrow> bool"
  defines r: "requiresLove \<equiv> (\<lambda>x. True)"
  shows "(\<forall>x. requiresLove x) \<and> requiresLove Assenting \<and> Assenting \<noteq> Loving \<and>
    \<not> (\<forall>x. requiresLove x \<longrightarrow> x = Loving)"
  unfolding r by (auto dest: spec[where x=Assenting])

lemma truth_can_be_the_good_of_intellect_without_making_every_knower_a_good_person:
  fixes knows reachesEnd goodExercise goodPerson :: "'p \<Rightarrow> bool"
  assumes found: "\<forall>p. knows p \<longrightarrow> reachesEnd p" and finality: "\<forall>p. reachesEnd p \<longrightarrow> goodExercise p"
    and knowledge: "knows unjustKnower" and unjust: "\<not> goodPerson unjustKnower"
  shows "(\<forall>p. knows p \<longrightarrow> goodExercise p) \<and> goodExercise unjustKnower \<and> \<not> (\<forall>p. goodExercise p \<longrightarrow> goodPerson p)"
  using found finality knowledge unjust by blast

lemma voluntary_assent_assigns_faith_an_intellectual_subject_and_preserves_the_distinct_command:
  fixes subject elicits commands :: "'h \<Rightarrow> 'p"
  assumes assent: "elicits faith = intellect" and seat: "\<forall>h. subject h = elicits h"
    and voluntary: "commands faith = will" and distinct: "intellect \<noteq> will"
  shows "subject faith = intellect \<and> commands faith = will \<and> subject faith \<noteq> commands faith"
proof -
  have cognitive: "subject faith = intellect"
    by (rule the_immediate_subject_of_faith_is_the_intellect[where immediatePower=elicits and subjectOf=subject and faith=faith and intellect=intellect, OF assent seat])
  then show ?thesis using voluntary distinct by simp
qed

datatype power_kind = Speculative | Practical | AgentIntellect | RightWill
datatype intellectual_habit = Science | Prudence

fun faculty_of :: "intellectual_habit \<Rightarrow> power_kind" where
  "faculty_of Science = Speculative" | "faculty_of Prudence = Practical"
fun principle_of :: "intellectual_habit \<Rightarrow> power_kind" where
  "principle_of Science = AgentIntellect" | "principle_of Prudence = RightWill"

lemma the_analogy_of_science_and_prudence_preserves_the_order_and_distinguishes_their_principles:
  "(\<forall>h. faculty_of h \<noteq> principle_of h) \<and> principle_of Science \<noteq> principle_of Prudence \<and>
   (faculty_of Prudence = Practical \<and> principle_of Prudence = RightWill) \<and>
   (faculty_of Science = Speculative \<and> principle_of Science = AgentIntellect)"
  by (auto; case_tac h; simp)

end
