theory The_Troubled_Eye_And_The_Openly_Angry_Person
  imports An_Injury_Remembered_And_A_Second_Occasion_Of_Anger What_Anger_Hears_From_Reason Aquinas_HumanKnowledge
begin

lemma an_organ_independent_intellect_can_be_impeded_in_exercise_through_disordered_sensory_assistance:
  fixes angry pressed pursues vehement heat outward sensesImpeded judgesFreely usesOrgan :: "'e \<Rightarrow> bool"
  assumes passion: "angry e" and presence: "\<forall>x. angry x \<longrightarrow> pressed x"
    and redress: "\<forall>x. angry x \<longrightarrow> pursues x" and force0: "\<forall>x. pressed x \<longrightarrow> vehement x"
    and body: "\<forall>x. pursues x \<longrightarrow> vehement x \<longrightarrow> heat x" and signs: "\<forall>x. heat x \<longrightarrow> outward x"
    and organs: "\<forall>x. heat x \<longrightarrow> sensesImpeded x" and needs: "\<forall>x. judgesFreely x \<longrightarrow> \<not> sensesImpeded x"
    and properAct: "\<not> usesOrgan e"
  shows "(outward e \<and> \<not> judgesFreely e) \<and> \<not> usesOrgan e \<and> \<not> (\<forall>x. \<not> judgesFreely x \<longrightarrow> usesOrgan x)"
proof -
  have bodily: "heat e \<and> outward e" by (rule a_present_wrong_can_explain_the_bodily_heat_of_a_vehement_pursuit_of_redress[OF passion presence redress force0 body signs])
  have impaired: "\<not> judgesFreely e" by (rule anger_can_disturb_judgment_indirectly[OF bodily[THEN conjunct1] organs needs])
  then show ?thesis using bodily properAct by blast
qed

lemma the_comparison_that_initiates_anger_can_coexist_with_an_unfinished_judgment_about_measure:
  fixes chosen due :: "'e \<Rightarrow> nat"
  assumes passion: "angry e" and redress: "\<forall>x. angry x \<longrightarrow> seeks x"
    and weighs: "\<forall>x. seeks x \<longrightarrow> compares x" and hears: "\<forall>x. compares x \<longrightarrow> reasons x"
    and excess: "due e < chosen e" and rightMeasure: "\<forall>x. completed x \<longrightarrow> chosen x \<le> due x"
  shows "reasons e \<and> \<not> completed e \<and> \<not> (\<forall>x. compares x \<longrightarrow> completed x)"
  using a_comparison_of_redress_can_be_present_when_its_measure_is_excessive[where chosen=chosen and due=due, OF passion redress weighs hears excess] rightMeasure by blast

lemma publicly_shown_anger_does_not_identify_whether_discretion_or_frankness_explains_it:
  fixes cannotPlan frank actsOpenly discerns :: "'e \<Rightarrow> bool"
  assumes "cannotPlan rash \<and> \<not> discerns rash" "frank forthright \<and> discerns forthright"
    "\<forall>x. cannotPlan x \<longrightarrow> actsOpenly x" "\<forall>x. frank x \<longrightarrow> actsOpenly x"
  shows "(actsOpenly rash \<and> actsOpenly forthright) \<and>
    \<not> (\<forall>x. actsOpenly x \<longrightarrow> discerns x) \<and> \<not> (\<forall>x. actsOpenly x \<longrightarrow> \<not> discerns x)"
  using assms by blast

lemma contrast_and_surprise_can_sharpen_the_estimate_of_loss_while_anger_hinders_later_deliberation:
  fixes contrast surprise lossSalient grieves angry clearLater :: "'e \<Rightarrow> bool"
  assumes "contrast e \<and> surprise e" "\<forall>x. contrast x \<longrightarrow> surprise x \<longrightarrow> lossSalient x"
    "\<forall>x. lossSalient x \<longrightarrow> grieves x" "\<forall>x. grieves x \<longrightarrow> angry x" "\<forall>x. angry x \<longrightarrow> \<not> clearLater x"
  shows "lossSalient e \<and> grieves e \<and> angry e \<and> \<not> clearLater e \<and> \<not> (\<forall>x. lossSalient x \<longrightarrow> clearLater x)"
  using assms by blast

lemma a_clouded_eye_in_the_psalm_lecture_need_not_entail_blindness_or_identify_the_bearer_of_anger:
  fixes angeredAt affects :: "'p \<Rightarrow> 'p \<Rightarrow> bool" and seesClearly canSee :: "'p \<Rightarrow> bool"
  assumes "persecutor \<noteq> speaker" "angeredAt persecutor speaker \<and> affects persecutor speaker"
    "\<not> seesClearly speaker" "canSee speaker"
  shows "(\<exists>p. p \<noteq> speaker \<and> angeredAt p speaker \<and> affects p speaker) \<and> \<not> (\<forall>p. \<not> seesClearly p \<longrightarrow> \<not> canSee p)"
  using assms by blast

lemma grading_visibility_and_grading_severity_need_not_give_the_same_order:
  shows "let evident = (\<lambda>anger. if anger then 2::nat else 1); severity = (\<lambda>anger. if anger then 1::nat else 2)
    in evident False < evident True \<and> severity True < severity False"
  by (simp add: Let_def)

lemma sleep_and_inebriation_illustrate_the_need_for_sensory_access_to_complete_a_judgment:
  fixes perfect compares access :: "'e \<Rightarrow> bool"
  assumes standard: "\<forall>x. perfect x \<longrightarrow> compares x" and empirical: "\<forall>x. compares x \<longrightarrow> access x"
    and asleep: "\<not> access sleeper" and intoxicated: "\<not> access drinker" and awake: "perfect sober"
  shows "(\<not> perfect sleeper \<and> \<not> perfect drinker) \<and> access sober \<and> sleeper \<noteq> sober"
proof -
  have a: "\<not> perfect sleeper" by (rule suspension_of_sense_limits_complete_judgment[OF standard empirical asleep])
  have b: "\<not> perfect drinker" by (rule suspension_of_sense_limits_complete_judgment[OF standard empirical intoxicated])
  show ?thesis using a b standard empirical awake by blast
qed

end
