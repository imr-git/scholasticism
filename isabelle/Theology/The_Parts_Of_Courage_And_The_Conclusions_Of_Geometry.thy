theory The_Parts_Of_Courage_And_The_Conclusions_Of_Geometry
  imports Moral_Habit_Distinctions Moral_Habit_Growth Parts_Of_Fortitude
begin

lemma extending_a_habit_to_two_matters_does_not_split_the_specifying_aspect:
  assumes "\<forall>x. exercised x \<longrightarrow> aspect x = one" "exercised a" "exercised b" "a \<noteq> b"
  shows "aspect a = aspect b \<and> \<not> (\<forall>x y. exercised x \<longrightarrow> exercised y \<longrightarrow> aspect x = aspect y \<longrightarrow> x=y)"
  using unity_of_a_habit_despite_many_applications[OF assms] assms(2,3) by blast

lemma gradual_firmness_can_have_an_imperfect_first_stage_of_the_very_same_habit:
  fixes habit :: "'f" and needed :: nat assumes "1 < needed"
  shows "\<exists>stage::nat \<Rightarrow> 'f \<times> nat. (\<forall>t. fst (stage t) = habit) \<and> 0 < snd (stage 1) \<and>
    snd (stage 1) < needed \<and> needed \<le> snd (stage needed)"
  apply (rule exI[where x="\<lambda>t::nat. (habit,t)"])
  using assms by simp

lemma every_named_work_of_fortitude_is_compatible_with_one_bearer_and_one_habit:
  fixes fortitude :: "'h"
  shows "\<exists>possessed::courageous_mode \<Rightarrow> courageous_stage \<Rightarrow> 'h. \<forall>p. \<exists>m s. courage_component m s = p \<and> possessed m s = fortitude"
proof -
  have coverage: "\<forall>p. \<exists>m s. courage_component m s = p"
    using each_of_ciceros_four_parts_answers_a_distinct_work_of_fortitude by blast
  show ?thesis
    apply (rule exI[where x="\<lambda>_::courageous_mode. \<lambda>_::courageous_stage. fortitude"])
    using coverage by simp
qed

lemma what_is_one_species_under_a_genus_need_not_be_a_concurrent_part_of_every_instance:
  defines "first \<equiv> (\<lambda>x::bool. x=True)" and "second \<equiv> (\<lambda>x::bool. x=False)"
  shows "(\<forall>x. first x \<or> second x) \<and> (\<forall>x. \<not>(first x \<and> second x)) \<and>
    \<not> (\<forall>x. first x \<or> second x \<longrightarrow> first x \<and> second x)"
  unfolding first_def second_def by auto

lemma sharing_fortitudes_mode_in_great_expenditure_does_not_make_expenditure_mortal_danger:
  defines "firm \<equiv> (\<lambda>_::bool. True)" and "mortal \<equiv> (\<lambda>x::bool. x=True)"
  shows "(\<exists>x. firm x \<and> mortal x) \<and> (\<exists>y. firm y \<and> \<not> mortal y)"
  unfolding firm_def mortal_def by auto

lemma learning_a_further_conclusion_can_perfect_a_science_already_possessed:
  fixes geometry :: "'field" and initial :: "'c mastery"
  assumes "knows initial old" "\<not> knows initial fresh"
  shows "\<exists>after::'field \<times> 'c mastery. fst after = geometry \<and> knows (snd after) old \<and>
    knows (snd after) fresh \<and> \<not> knows initial fresh \<and> (\<forall>c. knows initial c \<longrightarrow> knows (snd after) c)"
proof -
  obtain larger :: "'c mastery" where retain: "\<forall>c. knows initial c \<longrightarrow> knows larger c" and new: "knows larger fresh"
    using enlargement_by_new_conclusion[OF assms(2)] by blast
  show ?thesis
    apply (rule exI[where x="(geometry,larger)"])
    using retain new assms by auto
qed

lemma an_exterior_angle_result_serves_as_a_premise_for_a_further_geometrical_conclusion:
  fixes add :: "'angle \<Rightarrow> 'angle \<Rightarrow> 'angle"
  assumes "exterior = add a b" "add exterior c = straight"
  shows "add (add a b) c = straight"
  using assms by simp

end
