theory The_Pupil_Who_Has_Yet_To_Learn_Grammar
  imports Moral_Habit_Subjects Aquinas_HumanSoul
begin

lemma knowing_grammar_and_needing_to_learn_it_cannot_be_distinguished_by_one_common_subject_alone:
  fixes subj :: "'p \<Rightarrow> 'i" and grammar :: "'p \<Rightarrow> bool"
  assumes "grammar teacher" "\<not> grammar pupil" "subj teacher = subj pupil"
  shows "\<not> (\<exists>bears. \<forall>person. grammar person \<longleftrightarrow> bears (subj person))"
  using assms by metis

lemma the_same_receptive_subject_can_be_paired_with_distinct_images_in_different_thinkers:
  "\<exists>subj :: bool \<Rightarrow> unit. \<exists>imag :: bool \<Rightarrow> bool. subj True = subj False \<and> imag True \<noteq> imag False \<and>
     (subj True, imag True) \<noteq> (subj False, imag False)"
  by (rule exI[of _ "\<lambda>_. ()"], rule exI[of _ "\<lambda>p. p"], simp)

lemma personal_acts_grounded_in_their_proper_principles_exclude_a_numerically_identical_principle:
  fixes intellect :: "'p \<Rightarrow> 'i" and act :: "'p \<Rightarrow> 'a" and operation :: "'i \<Rightarrow> 'a"
  assumes different: "act teacher \<noteq> act pupil" and ground: "\<forall>p. act p = operation (intellect p)"
  shows "teacher \<noteq> pupil \<and> intellect teacher \<noteq> intellect pupil"
proof -
  have separate: "intellect teacher \<noteq> intellect pupil"
    by (rule Aquinas_HumanSoul.distinct_acts_of_thinking_exclude_one_intellect_for_all
      [where plato=teacher and socrates=pupil and actOf=act and intellectOf=intellect and principalOperation=operation, OF different ground])
  show ?thesis using separate by auto
qed

lemma a_virtue_of_what_is_rational_in_itself_cannot_have_only_a_participatively_rational_subject:
  fixes seat :: "'h \<Rightarrow> 'p" and intellectual :: "'h \<Rightarrow> bool" and inItself :: "'p \<Rightarrow> bool"
  assumes "intellectual h" "\<forall>x. intellectual x \<longrightarrow> inItself (seat x)" "\<not> inItself sense"
  shows "seat h \<noteq> sense"
  using assms by metis

lemma knowledge_at_rest_has_an_actual_perfection_and_still_has_potential_for_its_exercise:
  "let learned = (\<lambda>s::nat. 1 \<le> s); active = (\<lambda>s::nat. s = 2) in
     \<not> learned 0 \<and> learned 1 \<and> \<not> active 1 \<and> learned 2 \<and> active 2 \<and> \<not> (\<forall>s. learned s \<longrightarrow> active s)"
proof -
  have counter: "\<not> (\<forall>s::nat. 1 \<le> s \<longrightarrow> s = 2)"
  proof
    assume all: "\<forall>s::nat. 1 \<le> s \<longrightarrow> s = 2"
    then have "(1::nat) = 2" by (rule allE[where x=1], simp)
    then show False by simp
  qed
  show ?thesis using counter by (simp add: Let_def)
qed

lemma the_source_of_a_required_image_can_differ_from_the_principal_bearer_of_the_habit_of_science:
  fixes faculty :: "'a \<Rightarrow> 'p" and subj :: "'h \<Rightarrow> 'p"
    and enables :: "'h \<Rightarrow> 'a \<Rightarrow> bool" and supplies :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes proper: "faculty thinking = intellect" and skill: "enables knowledge thinking"
    and perfection: "\<forall>h a. enables h a \<longrightarrow> subj h = faculty a"
    and img: "supplies imagination thinking" and distinct: "intellect \<noteq> imagination"
  shows "subj knowledge = intellect \<and> supplies imagination thinking \<and> subj knowledge \<noteq> imagination"
proof -
  have seat: "subj knowledge = intellect"
    by (rule Moral_Habit_Subjects.scientific_habit_in_the_intellect
      [where facultyOf=faculty and subjectOf=subj and enables=enables and considering=thinking and knowledge=knowledge and intellect=intellect, OF proper skill perfection])
  show ?thesis using seat img distinct by simp
qed

lemma equal_bodily_aptitude_can_accompany_unequal_acquired_knowledge:
  "\<exists>apt knows :: bool \<Rightarrow> bool. (\<forall>p. apt p) \<and> knows True \<and> \<not> knows False \<and>
    \<not> (\<forall>a b. (apt a \<longleftrightarrow> apt b) \<longrightarrow> (knows a \<longleftrightarrow> knows b))"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>p. p"], auto)

lemma receiving_a_new_intelligible_does_not_logically_require_receiving_a_sensible_form_as_matter:
  "\<exists>presentlyKnown canLearn :: bool \<Rightarrow> bool. \<exists>materiallyReceptive :: bool.
    presentlyKnown True \<and> \<not> presentlyKnown False \<and> canLearn False \<and> \<not> materiallyReceptive \<and>
    \<not> ((\<exists>obj. canLearn obj \<and> \<not> presentlyKnown obj) \<longrightarrow> materiallyReceptive)"
  by (rule exI[of _ "\<lambda>obj. obj"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ False], auto)

end
