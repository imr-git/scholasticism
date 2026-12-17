theory Moral_Habit_Subjects
  imports Moral_Habit
begin

lemma body_not_principal_subject_of_an_operative_habit:
  fixes natural instrumental principalBodilyHabit :: "'a \<Rightarrow> bool"
    and a :: "'a"
  assumes "natural a \<or> instrumental a"
    "\<forall> x. natural x \<longrightarrow> \<not> principalBodilyHabit x"
    "\<forall> x. instrumental x \<longrightarrow> \<not> principalBodilyHabit x"
  shows "\<not> principalBodilyHabit a"
  using assms by blast

lemma operative_habits_in_powers_of_soul:
  fixes operative :: "'h \<Rightarrow> bool"
    and proximate powerOfSoul :: "'p \<Rightarrow> bool"
    and inSubject :: "'h \<Rightarrow> 'p \<Rightarrow> bool"
    and h :: "'h"
  assumes "operative h"
    "\<forall> x. operative x \<longrightarrow> (\<exists> p. proximate p \<and> inSubject x p)"
    "\<forall> p. proximate p \<longrightarrow> powerOfSoul p"
  shows "\<exists> p. powerOfSoul p \<and> inSubject h p"
  using assms by blast

lemma instinct_fixed_to_one_excludes_operative_habit:
  fixes available :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and admitsHabit instinct :: "'p \<Rightarrow> bool"
    and p :: "'p"
  assumes "\<forall> s. admitsHabit s \<longrightarrow> (\<exists> a b. available s a \<and> available s b \<and> a \<noteq> b)"
    "\<forall> s a b. instinct s \<longrightarrow> available s a \<longrightarrow> available s b \<longrightarrow> a = b"
    "instinct p"
  shows "\<not> admitsHabit p"
proof -
  have fixed: "\<forall>a b. available p a \<longrightarrow> available p b \<longrightarrow> a = b"
    using assms(2,3) by blast
  show ?thesis by (rule unique_determination_excludes_habitual_disposition[OF assms(1) fixed])
qed

lemma scientific_habit_in_the_intellect:
  fixes facultyOf :: "'a \<Rightarrow> 'p"
    and subjectOf :: "'h \<Rightarrow> 'p"
    and enables :: "'h \<Rightarrow> 'a \<Rightarrow> bool"
    and intellect :: "'p"
    and knowledge :: "'h"
    and considering :: "'a"
  assumes "facultyOf considering = intellect"
    "enables knowledge considering"
    "\<forall> h a. enables h a \<longrightarrow> subjectOf h = facultyOf a"
  shows "subjectOf knowledge = intellect"
  using assms by metis

lemma rational_will_needs_operative_disposition:
  fixes rational multiple requiresDisposition :: "'p \<Rightarrow> bool"
    and will :: "'p"
  assumes "rational will"
    "\<forall> x. rational x \<longrightarrow> multiple x"
    "\<forall> x. multiple x \<longrightarrow> requiresDisposition x"
  shows "requiresDisposition will"
  using assms by blast

lemma angelic_immateriality_does_not_imply_pure_act:
  fixes immaterial pureAct beyondNature canReceive :: "'p \<Rightarrow> bool"
    and angel god :: "'p"
  assumes "immaterial angel"
    "\<forall> x. pureAct x \<longrightarrow> x = god"
    "angel \<noteq> god"
    "beyondNature angel"
    "\<forall> x. \<not> pureAct x \<longrightarrow> beyondNature x \<longrightarrow> canReceive x"
  shows "immaterial angel \<and> canReceive angel"
  using assms by blast

end
