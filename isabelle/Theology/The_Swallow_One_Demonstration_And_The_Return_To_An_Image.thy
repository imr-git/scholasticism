theory The_Swallow_One_Demonstration_And_The_Return_To_An_Image
  imports Moral_Habit_Causes Aquinas_IntellectualFaculty
begin

lemma one_demonstration_settles_a_conclusion_in_every_case_satisfying_its_premises:
  fixes major middle minor :: "'w \<Rightarrow> 'x \<Rightarrow> bool"
  assumes "\<forall>w x. middle w x \<longrightarrow> major w x" "\<forall>w x. minor w x \<longrightarrow> middle w x" "\<forall>w. minor w subject"
  shows "\<forall>w. major w subject"
  using assms by blast

lemma a_sign_compatible_with_opposite_outcomes_cannot_necessitate_assent:
  "\<exists>sign conclusion :: bool \<Rightarrow> bool. sign True \<and> sign False \<and> conclusion True \<and> \<not> conclusion False \<and>
    \<not> (\<forall>w. sign w \<longrightarrow> conclusion w) \<and> \<not> (\<forall>w. sign w \<longrightarrow> \<not> conclusion w)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>w. w"], auto)

datatype practice_setting = Tested | Further | Another

lemma one_choice_of_any_intensity_can_agree_while_the_usual_inclination_differs:
  fixes intensity :: nat
  shows "\<exists>traceA traceB :: practice_setting \<Rightarrow> nat.
    traceA Tested = Suc intensity \<and> traceB Tested = Suc intensity \<and>
    (0 < traceA Further \<and> 0 < traceA Another) \<and> (traceB Further = 0 \<and> traceB Another = 0)"
  by (rule exI[of _ "\<lambda>i. if i = Tested then Suc intensity else 1"],
      rule exI[of _ "\<lambda>i. if i = Tested then Suc intensity else 0"], simp)

lemma an_unsettled_customary_range_blocks_acquisition_of_moral_virtue_by_that_one_choice:
  fixes particular settledOrdinarily moralHabit :: "'a \<Rightarrow> bool"
  assumes particular_act: "particular act" and unsettled: "\<forall>x. particular x \<longrightarrow> \<not> settledOrdinarily x"
    and habitual: "\<forall>x. moralHabit x \<longrightarrow> settledOrdinarily x"
  shows "particular act \<and> \<not> moralHabit act \<and> \<not> (\<forall>x. particular x \<longrightarrow> moralHabit x)"
proof -
  have absent: "\<not> moralHabit act"
    by (rule Moral_Habit_Causes.one_act_does_not_form_moral_virtue
      [where singleParticular=particular and settlesAll=settledOrdinarily and moralHabit=moralHabit and a=act,
      OF particular_act unsettled habitual])
  show ?thesis using particular_act absent by blast
qed

lemma one_good_day_cannot_identify_the_course_of_the_complete_life:
  "\<exists>lifeA lifeB :: nat \<Rightarrow> bool. lifeA 0 \<and> lifeB 0 \<and> (\<forall>n. lifeA n) \<and> \<not> (\<forall>n. lifeB n)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>n::nat. n = 0"], auto)

lemma whether_one_application_removes_a_resistance_depends_on_its_relative_strength:
  fixes resistance weak strong :: nat
  assumes "weak < resistance" "resistance \<le> strong"
  shows "0 < resistance - weak \<and> resistance - strong = 0"
  using assms by arith

lemma acquiring_the_conclusion_in_one_reasoning_can_precede_its_firm_impression_in_memory:
  fixes potential actual receives retains :: "'e \<Rightarrow> 'f \<Rightarrow> bool" and receptive :: "'e \<Rightarrow> bool"
  assumes initial: "potential pupil conclusion" and settled: "actual pupil conclusion"
    and acquisition: "\<forall>p c. potential p c \<longrightarrow> actual p c \<longrightarrow> receives p c"
    and kind: "\<forall>p c. receives p c \<longrightarrow> receptive p" and notRehearsed: "\<not> retains pupil conclusion"
  shows "receptive pupil \<and> actual pupil conclusion \<and> \<not> (\<forall>p c. actual p c \<longrightarrow> retains p c)"
proof -
  have reception: "receptive pupil"
    by (rule Aquinas_IntellectualFaculty.learning_instantiates_reception_in_the_broad_sense
      [where initiallyPotential=potential and laterActual=actual and receives=receives and receptive=receptive
      and learner=pupil and truth=conclusion, OF initial settled acquisition kind])
  show ?thesis using reception settled notRehearsed by blast
qed

lemma contemplation_of_an_image_as_past_and_as_present_can_have_different_memorial_effects:
  fixes revisits asPast reinforces :: "'a \<Rightarrow> bool"
  assumes "revisits reminder \<and> revisits bareImage" "asPast reminder" "\<not> asPast bareImage"
    "\<forall>a. revisits a \<longrightarrow> (reinforces a \<longleftrightarrow> asPast a)"
  shows "reinforces reminder \<and> \<not> reinforces bareImage \<and> \<not> (\<forall>a. revisits a \<longrightarrow> reinforces a)"
  using assms by blast

lemma the_last_of_several_equal_steps_can_complete_a_change_the_first_would_leave_unfinished:
  fixes needed :: nat
  assumes "1 < needed"
  shows "\<not> needed \<le> 1 \<and> (needed - 1) < needed \<and> needed \<le> (needed - 1) + 1"
  using assms by arith

end

