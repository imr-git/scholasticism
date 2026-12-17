theory The_Tamed_Animal_And_The_Practice_Of_Recollection
  imports Moral_Habit_Subjects Memory_Understanding_And_Learning_Disputed
begin

lemma what_is_fixed_under_instinct_can_be_open_to_different_actions_under_command:
  fixes available :: "bool \<Rightarrow> 'a \<Rightarrow> bool" and admitsHabit :: "bool \<Rightarrow> bool"
  assumes alternatives: "\<forall>s. admitsHabit s \<longrightarrow> (\<exists>a b. available s a \<and> available s b \<and> a \<noteq> b)"
    and fixed: "\<forall>a b. available False a \<longrightarrow> available False b \<longrightarrow> a = b"
    and choice: "available True p \<and> available True q \<and> p \<noteq> q"
  shows "\<not> admitsHabit False \<and> \<not> (\<forall>s a b. available s a \<longrightarrow> available s b \<longrightarrow> a = b)"
proof -
  have mode: "\<forall>s a b. s = False \<longrightarrow> available s a \<longrightarrow> available s b \<longrightarrow> a = b" using fixed by simp
  have no: "\<not> admitsHabit False"
    by (rule Moral_Habit_Subjects.instinct_fixed_to_one_excludes_operative_habit
      [where instinct="\<lambda>s. s = False" and p=False and available=available and admitsHabit=admitsHabit],
      rule alternatives, rule mode, simp)
  show ?thesis using no choice by blast
qed

lemma sharing_the_absence_of_reasoning_does_not_transfer_the_nutritive_powers_exclusion_of_virtue:
  fixes reasons obeys supportsVirtue :: "'p \<Rightarrow> bool"
  assumes "\<not> reasons nutrition \<and> \<not> reasons appetite" "\<not> obeys nutrition"
    "\<forall>p. supportsVirtue p \<longrightarrow> obeys p" "supportsVirtue appetite"
  shows "\<not> supportsVirtue nutrition \<and> obeys appetite \<and> appetite \<noteq> nutrition \<and>
    \<not> (\<forall>p. \<not> reasons p \<longrightarrow> \<not> supportsVirtue p)"
  using assms by metis

lemma another_agents_training_can_alter_conduct_without_giving_the_animal_command_over_its_use:
  fixes retainsTraining tamed selfCommands properHabit healthy :: "'b \<Rightarrow> bool"
  assumes "retainsTraining animal" "\<forall>b. retainsTraining b \<longrightarrow> tamed b" "healthy animal"
    "\<forall>b. properHabit b \<longrightarrow> selfCommands b" "\<not> selfCommands animal"
  shows "healthy animal \<and> tamed animal \<and> \<not> properHabit animal \<and> \<not> (\<forall>b. tamed b \<longrightarrow> selfCommands b)"
  using assms by blast

lemma the_same_outward_restraint_can_proceed_from_fear_or_from_love_of_the_good:
  "\<exists>refrains fromFear forLove :: bool \<Rightarrow> bool.
    refrains False \<and> refrains True \<and> fromFear False \<and> forLove True \<and> \<not> forLove False \<and>
    \<not> (\<forall>b. refrains b \<longrightarrow> forLove b)"
  by (rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>b. \<not> b"], rule exI[of _ "\<lambda>b. b"], auto)

lemma knowledge_of_universals_is_not_required_for_every_deliberately_exercised_sensitive_capacity:
  fixes sensitive knowsUniversals practiced :: "'p \<Rightarrow> bool"
  assumes "sensitive remember \<and> sensitive desire" "practiced remember \<and> practiced desire"
    "\<forall>p. sensitive p \<longrightarrow> \<not> knowsUniversals p"
  shows "\<not> knowsUniversals remember \<and> \<not> knowsUniversals desire \<and> practiced desire \<and>
    \<not> (\<forall>p. sensitive p \<longrightarrow> \<not> knowsUniversals p \<longrightarrow> \<not> practiced p)"
  using assms by blast

lemma two_familiar_stages_of_recollection_can_recover_the_season_from_the_initial_image:
  fixes cue :: "'a \<Rightarrow> 'a"
  assumes head: "follow_cue cue m milk = middle" and tail: "follow_cue cue n middle = autumn"
  shows "follow_cue cue (m+n) milk = autumn"
proof -
  have split: "follow_cue cue (m+n) milk = follow_cue cue n (follow_cue cue m milk)"
    by (rule Memory_Understanding_And_Learning_Disputed.a_memorial_sequence_can_recover_a_later_item_by_ordered_recollection)
  show ?thesis using split head tail by simp
qed

lemma recollecting_a_color_can_persist_when_the_external_object_is_absent:
  "\<exists>present remembers sees :: bool \<Rightarrow> bool.
    (\<forall>s. sees s \<longrightarrow> present s) \<and> sees True \<and> remembers True \<and> remembers False \<and>
      \<not> present False \<and> \<not> (\<forall>s. remembers s \<longrightarrow> sees s)"
  by (rule exI[of _ "\<lambda>b. b"], rule exI[of _ "\<lambda>_. True"], rule exI[of _ "\<lambda>b. b"], auto)

lemma repeated_appetitive_responses_can_give_contrary_dispositions_in_one_responsive_power:
  fixes seat :: "'h \<Rightarrow> 'p" and established :: "bool \<Rightarrow> 'h \<Rightarrow> bool" and conforms :: "'h \<Rightarrow> bool"
  assumes "established False courage \<and> established True rashness" "seat courage = p \<and> seat rashness = p"
    "conforms courage \<and> \<not> conforms rashness"
  shows "\<exists>h k. seat h = p \<and> seat k = p \<and> established False h \<and> established True k \<and> conforms h \<and> \<not> conforms k \<and> h \<noteq> k"
  using assms by metis

end
