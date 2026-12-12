theory The_Practised_Hand_And_The_Heat_Of_A_Body
  imports Moral_Habit_Subjects The_Measure_Of_Health_And_The_Stability_Of_Knowledge
begin

lemma a_hand_can_be_trained_for_a_voluntary_work_without_being_its_principal_subject:
  fixes natural instrumental principal trained :: "'a \<Rightarrow> bool"
  assumes as_tool: "instrumental playing" and practice: "trained playing"
    and fixed: "\<forall>a. natural a \<longrightarrow> \<not> principal a" and tool: "\<forall>a. instrumental a \<longrightarrow> \<not> principal a"
  shows "trained playing \<and> \<not> principal playing \<and> \<not> (\<forall>a. trained a \<longrightarrow> principal a)"
proof -
  have div: "natural playing \<or> instrumental playing" using as_tool by blast
  have indirect: "\<not> principal playing"
    using body_not_principal_subject_of_an_operative_habit[where a=playing and natural=natural and instrumental=instrumental and principalBodilyHabit=principal, OF div fixed tool] .
  show ?thesis using indirect practice by blast
qed

lemma endurance_while_the_present_subject_lasts_and_endurance_longer_than_another_condition_are_relative:
  defines "constitution_persists \<equiv> (\<lambda>t::nat. t < 3)" and "condition_retained \<equiv> (\<lambda>t::nat. t < 3)"
    and "short_condition \<equiv> (\<lambda>t::nat. t < 1)"
  shows "(\<forall>t. constitution_persists t \<longrightarrow> condition_retained t) \<and> condition_retained 2 \<and> \<not> short_condition 2 \<and> \<not> (\<forall>t. condition_retained t)"
proof -
  have lost: "\<not> condition_retained 3" by (simp add: condition_retained_def)
  hence "\<not> (\<forall>t. condition_retained t)" by blast
  then show ?thesis by (simp add: condition_retained_def constitution_persists_def short_condition_def)
qed

lemma a_qualified_name_for_chronic_illness_does_not_make_every_bodily_disposition_a_habit_without_qualification:
  assumes "\<forall>d. bodily d \<longrightarrow> long_lasting d \<longrightarrow> may_be_called d"
    "bodily chronic \<and> long_lasting chronic" "bodily short \<and> \<not> strictly_habit short"
  shows "may_be_called chronic \<and> \<not> (\<forall>d. bodily d \<longrightarrow> strictly_habit d)"
  using assms by blast

lemma an_explicit_bodily_instance_overrules_an_exclusively_psychological_reading_of_the_examples:
  assumes "first_kind health \<and> \<not> psychological health" "introduced health \<and> introduced virtue"
  shows "introduced health \<and> introduced virtue \<and> \<not> (\<forall>q. first_kind q \<longrightarrow> psychological q)"
  using assms by blast

lemma heat_as_an_existing_affective_quality_refutes_assigning_every_completed_change_exclusively_to_the_first_kind:
  assumes "completed heat \<and> third heat" "\<forall>q. exclusively_first q \<longrightarrow> \<not> third q"
  shows "\<not> (\<forall>q. completed q \<longrightarrow> exclusively_first q)"
  using assms by blast

lemma acquisition_of_the_power_to_warm_another_can_leave_the_formal_kind_of_heat_unchanged:
  defines "transmits_heat \<equiv> (\<lambda>n::nat. 2 \<le> n)" and "thermal_kind \<equiv> (\<lambda>n::nat. True)"
  shows "\<not> transmits_heat 1 \<and> transmits_heat 2 \<and> thermal_kind 1 = thermal_kind 2 \<and>
    \<not> (\<forall>a b. transmits_heat a \<noteq> transmits_heat b \<longrightarrow> thermal_kind a \<noteq> thermal_kind b)"
proof -
  have h: "\<not> transmits_heat 1 \<and> transmits_heat 2 \<and> thermal_kind 1 = thermal_kind 2"
    by (simp add: transmits_heat_def thermal_kind_def)
  then show ?thesis by blast
qed

lemma change_in_the_proportion_of_bodily_qualities_can_change_health_while_heat_remains_in_both_states:
  assumes both: "warm before \<and> warm after" and d: "disposition before" and f: "fits before" and g: "\<not> fits after"
    and orientation: "\<forall>s. disposition s \<longrightarrow> ordered s" and norm: "\<forall>s. ordered s \<longrightarrow> fits s \<longrightarrow> well s"
    and needed: "\<forall>s. well s \<longrightarrow> fits s"
  shows "warm before \<and> warm after \<and> well before \<and> \<not> well after \<and> before \<noteq> after"
  using the_presence_of_heat_in_two_subjects_does_not_settle_whether_both_are_well_disposed[where a=before and b=after and warm=warm and habit=disposition and fits=fits and ordered=ordered and well=well, OF both d f g orientation norm needed] f g by blast

end
