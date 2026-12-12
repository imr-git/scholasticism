theory The_Recovered_Virtues_And_The_Disposition_Of_Their_Recipient
  imports Lombard_Cardinal_Virtues_And_Fear_Arguments Aquinas_TertiaRestorationAndParts The_Measure_Of_Ingratitude_And_The_End_Of_An_Act
begin

lemma a_habit_which_presupposes_faith_cannot_be_the_first_explanatory_cause_of_every_virtue:
  fixes penance faith :: "'h"
    and dependsOn :: "'h \<Rightarrow> 'h \<Rightarrow> bool"
    and first :: "'h \<Rightarrow> bool"
  assumes "dependsOn penance faith"
    "\<forall> h. first h \<longrightarrow> \<not> (\<exists> x. dependsOn h x)"
  shows "\<not> first penance"
  by (rule having_an_explanatory_principle_in_faith_hope_and_charity_excludes_absolute_priority_among_virtues[where penance=penance and faith=faith and dependsOn=dependsOn and first=first, OF assms(1,2)])

lemma the_sacramental_cause_of_grace_can_restore_both_the_habit_of_penance_and_the_virtues_it_presupposes:
  fixes penance faith :: "'h"
    and sacrament givesGrace :: "bool"
    and restored :: "'h \<Rightarrow> bool"
    and fromGrace :: "'h \<Rightarrow> bool"
  assumes "sacrament"
    "sacrament \<longrightarrow> givesGrace"
    "fromGrace penance \<and> fromGrace faith"
    "\<forall> h. fromGrace h \<longrightarrow> givesGrace \<longrightarrow> restored h"
  shows "restored penance \<and> restored faith"
  using assms by blast

lemma a_human_act_cannot_be_the_principal_source_of_an_infused_virtue_on_the_objections_divine_source_premise:
  fixes contrition :: "'a"
    and human principal :: "'a \<Rightarrow> bool"
  assumes "human contrition"
    "\<forall> a. human a \<longrightarrow> \<not> principal a"
  shows "human contrition \<and> \<not> principal contrition"
  using assms by blast

lemma the_first_act_can_dispose_to_grace_while_the_following_acts_flow_from_the_grace_already_received:
  fixes contrition satisfaction :: "'a"
    and first later disposes flowsFromGrace :: "'a \<Rightarrow> bool"
    and graceGiven :: "bool"
  assumes "first contrition \<and> later satisfaction"
    "\<forall> a. first a \<longrightarrow> disposes a"
    "disposes contrition \<longrightarrow> graceGiven"
    "\<forall> a. graceGiven \<longrightarrow> later a \<longrightarrow> flowsFromGrace a"
  shows "disposes contrition \<and> graceGiven \<and> flowsFromGrace satisfaction"
  using assms by blast

lemma the_penitents_difficulty_would_disprove_the_virtue_if_its_presence_excluded_every_impediment_to_action:
  fixes penitent :: "'p"
    and difficulty restored :: "'p \<Rightarrow> bool"
  assumes "difficulty penitent"
    "\<forall> p. restored p \<longrightarrow> \<not> difficulty p"
  shows "\<not> restored penitent"
  using assms by blast

lemma a_lingering_inclination_can_explain_difficulty_in_acting_while_the_fault_no_longer_governs_the_reconciled_person:
  fixes person :: "'p"
    and reunited turnedAway trace weakened dominates difficulty :: "'p \<Rightarrow> bool"
  assumes "reunited person"
    "\<forall> p. reunited p \<longrightarrow> \<not> turnedAway p"
    "trace person"
    "\<forall> p. reunited p \<longrightarrow> trace p \<longrightarrow> weakened p"
    "\<forall> p. weakened p \<longrightarrow> \<not> dominates p"
    "\<forall> p. trace p \<longrightarrow> difficulty p"
  shows "\<not> turnedAway person \<and> difficulty person \<and> \<not> dominates person"
proof -
  have h: "\<not> turnedAway person \<and> trace person \<and> weakened person \<and> \<not> dominates person" by (rule a_disposition_from_previous_acts_can_remain_after_pardon_without_governing_the_newly_reconciled_person[where person=person and reunited=reunited and turnedAway=turnedAway and formedTrace=trace and weakened=weakened and dominates=dominates, OF assms(1-5)])
  from h assms(6) show ?thesis by blast
qed

lemma the_robe_interpreted_as_wisdom_and_the_four_virtues_named_in_wisdom_yield_four_distinct_senses_in_which_the_son_receives_a_gift:
  fixes sobriety prudence justice virtue :: "'n"
    and temperance prudential just strength :: "'v"
    and signifies :: "'n \<Rightarrow> 'v"
    and cited :: "'n \<Rightarrow> bool"
    and robe wisdom :: "bool"
    and receives :: "'v \<Rightarrow> bool"
  assumes "cited sobriety \<and> cited prudence \<and> cited justice \<and> cited virtue"
    "signifies sobriety = temperance"
    "signifies prudence = prudential"
    "signifies justice = just"
    "signifies virtue = strength"
    "robe"
    "robe \<longrightarrow> wisdom"
    "\<forall> v. wisdom \<longrightarrow> (\<exists> n. cited n \<and> signifies n = v) \<longrightarrow> receives v"
  shows "receives temperance \<and> receives prudential \<and> receives just \<and> receives strength"
proof -
  have h: "(\<exists>n. cited n \<and> signifies n = temperance) \<and> (\<exists>n. cited n \<and> signifies n = prudential) \<and> (\<exists>n. cited n \<and> signifies n = just) \<and> (\<exists>n. cited n \<and> signifies n = strength)" by (rule the_four_virtues_in_wisdom_can_be_recovered_under_two_different_latin_names[where sobriety=sobriety and prudence=prudence and justice=justice and virtue=virtue and temperance=temperance and prudential=prudential and just=just and strength=strength and signifies=signifies and cited=cited, OF assms(1-5)])
  from h assms(6-8) show ?thesis by blast
qed

lemma the_infusion_required_by_pardon_entails_recovery_of_each_virtue_which_derives_from_that_root:
  fixes person :: "'p"
    and restored pardoned grace :: "'p \<Rightarrow> bool"
    and infused :: "'v \<Rightarrow> bool"
    and possesses :: "'p \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "restored person"
    "\<forall> p. restored p \<longrightarrow> pardoned p"
    "\<forall> p. pardoned p \<longrightarrow> grace p"
    "\<forall> p v. grace p \<longrightarrow> infused v \<longrightarrow> possesses p v"
  shows "\<forall> v. infused v \<longrightarrow> possesses person v"
proof -
  have root: "\<forall>p. restored p \<longrightarrow> grace p" using assms(2,3) by blast
  show ?thesis by (rule the_common_root_of_infused_virtues_explains_why_they_are_restored_together[where person=person and restoredByPenance=restored and grace=grace and infusedVirtue=infused and possesses=possesses, OF assms(1) root assms(4)])
qed

end
