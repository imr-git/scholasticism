theory The_Sleeping_Knower_And_The_Use_Of_A_Healthy_Eye
  imports Moral_Habit Continence_Obedience_The_Vow_And_The_Whole_Offering_Disputed
begin

datatype stage_of_knowledge = BeforeLearning | PossessingAtRest | ConsideringNow
fun possesses_science :: "stage_of_knowledge \<Rightarrow> bool" where
  "possesses_science BeforeLearning = False" | "possesses_science PossessingAtRest = True"
| "possesses_science ConsideringNow = True"
fun exercises_science :: "stage_of_knowledge \<Rightarrow> bool" where
  "exercises_science BeforeLearning = False" | "exercises_science PossessingAtRest = False"
| "exercises_science ConsideringNow = True"

lemma present_inactivity_leaves_open_whether_the_knower_already_possesses_the_science:
  shows "exercises_science BeforeLearning = exercises_science PossessingAtRest \<and>
    possesses_science BeforeLearning \<noteq> possesses_science PossessingAtRest \<and>
    possesses_science PossessingAtRest = possesses_science ConsideringNow \<and>
    exercises_science PossessingAtRest \<noteq> exercises_science ConsideringNow"
  by simp

lemma orientation_through_nature_reaches_both_the_operation_and_a_product_achieved_by_it:
  assumes disposes: "ordered habit nature" and aim: "ordered nature operation"
    and makes: "ordered operation product"
    and trans: "\<forall>x y z. ordered x y \<longrightarrow> ordered y z \<longrightarrow> ordered x z"
  shows "ordered habit operation \<and> ordered habit product"
  using habit_ordered_to_operation_through_nature[where ordered=ordered and disposition=habit and nature=nature and operation=operation, OF disposes aim trans] trans makes by blast

lemma all_habits_may_bear_on_operation_while_only_some_do_so_through_a_power_as_subject:
  assumes "\<forall>h. through_nature h \<longrightarrow> related h" "\<forall>h. in_power h \<longrightarrow> principally h"
    "\<forall>h. principally h \<longrightarrow> in_power h" "through_nature health \<and> \<not> in_power health" "in_power science"
  shows "related health \<and> \<not> principally health \<and> principally science \<and> \<not> (\<forall>h. related h \<longrightarrow> principally h)"
  using assms by blast

lemma priority_of_the_faculty_as_subject_does_not_reverse_the_priority_of_nature_in_classifying_qualities:
  defines "faculty_first \<equiv> (\<lambda>h::bool. if h then (1::nat) else 0)"
    and "nature_first \<equiv> (\<lambda>h::bool. if h then (0::nat) else 1)"
  shows "faculty_first False < faculty_first True \<and> nature_first True < nature_first False \<and>
    \<not> (\<forall>a b. faculty_first a < faculty_first b \<longrightarrow> nature_first a < nature_first b)"
proof -
  have f: "faculty_first False < faculty_first True" by (simp add: faculty_first_def)
  have n: "nature_first True < nature_first False" by (simp add: nature_first_def)
  then show ?thesis using f by (meson less_asym)
qed

lemma the_occasion_that_reveals_a_habit_need_not_be_the_occasion_of_its_acquisition:
  assumes marriage: "married abraham" and readiness: "ready abraham" and conduct: "\<not> abstains abraham"
    and prior: "patience False \<and> \<not> seen False" and trial: "patience True \<and> seen True"
  shows "(patience False \<and> patience True \<and> \<not> seen False \<and> seen True) \<and> \<not> (\<forall>p. ready p \<longrightarrow> abstains p)"
  using abrahams_conjugal_chastity_in_act_is_compatible_with_his_readiness_for_continence[where abraham=abraham and ready=ready and abstains=abstains and marriedChastity=married, OF marriage readiness conduct]
    prior trial by blast

lemma ability_at_will_and_exercise_at_need_leave_open_times_of_rest:
  defines "able \<equiv> (\<lambda>s::bool \<times> bool. True)" and "desired \<equiv> (\<lambda>s::bool \<times> bool. fst s)"
    and "needed \<equiv> (\<lambda>s::bool \<times> bool. snd s)" and "exercised \<equiv> (\<lambda>s::bool \<times> bool. snd s)"
  shows "(\<forall>s. desired s \<longrightarrow> able s) \<and> (\<forall>s. needed s \<longrightarrow> exercised s) \<and>
    (able (False,False) \<and> \<not> desired (False,False) \<and> \<not> exercised (False,False)) \<and> \<not> (\<forall>s. desired s \<longrightarrow> needed s)"
proof -
  have w: "desired (True,False) \<and> \<not> needed (True,False)" by (simp add: desired_def needed_def)
  then have "\<not> (\<forall>s. desired s \<longrightarrow> needed s)" by blast
  then show ?thesis by (simp add: able_def desired_def needed_def exercised_def)
qed

lemma successful_sight_on_one_occasion_does_not_establish_every_condition_of_a_sound_eye:
  assumes "sees blemished" "\<not> wholly_sound blemished" "sees tired" "\<not> repeatable tired"
  shows "\<not> (\<forall>e. sees e \<longrightarrow> wholly_sound e) \<and> \<not> (\<forall>e. sees e \<longrightarrow> painless e \<and> repeatable e)"
  using assms by blast
end
