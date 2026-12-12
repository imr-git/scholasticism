theory Force_Consent_And_Fear
  imports Omission_And_Elicited_Willing
begin

lemma force_can_defeat_the_execution_of_a_command_without_making_the_command_itself_involuntary:
  fixes will walk :: "'act"
    and elicited inclined forced blocked executes :: "'act \<Rightarrow> bool"
    and commands :: "'act \<Rightarrow> 'act \<Rightarrow> bool"
  assumes elicitation: "elicited will"
    and issued: "commands will walk"
    and restraint: "blocked walk"
    and obstruction: "(\<forall> a. blocked a \<longrightarrow> \<not> executes a)"
    and source: "(\<forall> a. elicited a \<longrightarrow> inclined a)"
    and external: "(\<forall> a. forced a \<longrightarrow> \<not> inclined a)"
  shows "\<not> executes walk \<and> \<not> forced will \<and> commands will walk"
proof -
  have prior: "commands will walk \<and> \<not> forced will \<and> \<not> executes walk"
    by (rule restraint_of_an_executive_power_can_leave_the_elicited_command_intact[where willing=will and walking=walk and elicited=elicited and inclined=inclined and forced=forced and blocked=blocked and executes=executes and commands=commands, OF elicitation issued restraint obstruction source external])
  then show ?thesis by blast
qed

lemma willing_to_receive_another_persons_action_is_a_contribution_by_the_patient:
  fixes patient :: "'person"
    and acts consents participates forced :: "'person \<Rightarrow> bool"
  assumes noExecution: "\<not> acts patient"
    and willing: "consents patient"
    and reception: "(\<forall> p. consents p \<longrightarrow> participates p)"
    and forceRule: "(\<forall> p. forced p \<longrightarrow> \<not> participates p)"
  shows "\<not> acts patient \<and> participates patient \<and> \<not> forced patient \<and> \<not> ((\<forall> p. \<not> acts p \<longrightarrow> forced p))"
using assms by blast

lemma the_motion_of_a_member_and_the_motion_of_the_whole_have_different_measures:
  fixes member whole :: "'subject"
    and movement :: "'motion"
    and contrary conforms :: "'subject \<Rightarrow> 'motion \<Rightarrow> bool"
  assumes resistance: "contrary member movement"
    and appetite: "conforms whole movement"
    and opposition: "(\<forall> s m. conforms s m \<longrightarrow> \<not> contrary s m)"
  shows "contrary member movement \<and> \<not> contrary whole movement \<and> member \<noteq> whole"
proof -
  have no: "\<not> contrary whole movement" using opposition appetite by blast
  then have different: "member \<noteq> whole" using resistance by auto
  with resistance no show ?thesis by blast
qed

lemma a_knowing_subject_under_force_supplies_an_instance_for_the_authorities:
  fixes a :: "'act"
    and forced opposed knowing againstWill involuntary :: "'act \<Rightarrow> bool"
  assumes extrinsic: "(\<forall> x. forced x \<longrightarrow> opposed x)"
    and sensitive: "(\<forall> x. knowing x \<longrightarrow> opposed x \<longrightarrow> againstWill x)"
    and refusal: "(\<forall> x. againstWill x \<longrightarrow> involuntary x)"
    and force: "forced a"
    and knows: "knowing a"
  shows "(\<exists> x. forced x \<and> knowing x \<and> involuntary x)"
proof -
  have effect: "involuntary a" by (rule violence_and_involuntariness[where forced=forced and opposingInclination=opposed and knowing=knowing and againstWill=againstWill and involuntary=involuntary, OF extrinsic sensitive refusal force knows])
  with force knows show ?thesis by blast
qed

lemma the_means_chosen_under_fear_fails_the_no_contribution_test_for_force:
  fixes means evil :: "'object"
    and repels :: "'object \<Rightarrow> 'object \<Rightarrow> bool"
    and feared willing contribution forced :: "'object \<Rightarrow> bool"
  assumes danger: "feared evil"
    and remedy: "repels means evil"
    and choosesRemedy: "(\<forall> m e. feared e \<longrightarrow> repels m e \<longrightarrow> willing m)"
    and contributes: "(\<forall> m. willing m \<longrightarrow> contribution m)"
    and violence: "(\<forall> m. forced m \<longrightarrow> \<not> contribution m)"
  shows "willing means \<and> contribution means \<and> \<not> forced means"
using assms by blast

lemma the_order_between_preserving_life_and_preserving_cargo_reverses_the_comparison_in_a_storm:
  fixes cargoLoss wreckLoss :: "nat"
  assumes valuable: "0 < cargoLoss"
    and peril: "cargoLoss < wreckLoss"
  shows "(cargoLoss < wreckLoss \<and> \<not> wreckLoss < cargoLoss) \<and> (0 < cargoLoss \<and> \<not> cargoLoss < 0)"
using assms by arith

fun cargo_cost :: "bool \<Rightarrow> bool \<Rightarrow> nat" where
  "cargo_cost storm jettison = (if jettison then 1 else if storm then 2 else 0)"

lemma jettison_is_preferred_in_the_actual_storm_and_rejected_under_the_counterfactual_calm:
  shows "cargo_cost True True < cargo_cost True False \<and> cargo_cost False False < cargo_cost False True \<and> \<not> ((\<forall> s. cargo_cost s True < cargo_cost s False))"
by (auto simp: cargo_cost.simps)

lemma a_mixed_choice_retains_the_actual_course_and_the_qualified_refusal:
  fixes storm calm :: "'situation"
    and cargo :: "'act"
    and chooses refuses :: "'situation \<Rightarrow> 'act \<Rightarrow> bool"
  assumes actual: "chooses storm cargo"
    and otherwise: "refuses calm cargo"
    and opposition: "(\<forall> s a. refuses s a \<longrightarrow> \<not> chooses s a)"
  shows "chooses storm cargo \<and> storm \<noteq> calm \<and> \<not> ((\<forall> s. chooses s cargo))"
proof -
  have mixed: "chooses storm cargo \<and> \<not> chooses calm cargo \<and> storm \<noteq> calm"
    by (rule fear_changes_the_circumstances_of_choice[where chooses=chooses and refuses=refuses and storm=storm and calm=calm and throwCargo=cargo, OF actual otherwise opposition])
  then show ?thesis by blast
qed

lemma the_objection_from_absence_of_sorrow_depends_on_the_classification_of_the_case_as_violent:
  fixes a :: "'act"
    and saidViolent involuntary sorrow :: "'act \<Rightarrow> bool"
  assumes supposed: "saidViolent a"
    and withoutSorrow: "\<not> sorrow a"
    and signOfSorrow: "(\<forall> x. involuntary x \<longrightarrow> sorrow x)"
  shows "\<not> ((\<forall> x. saidViolent x \<longrightarrow> involuntary x))"
using assms by blast

lemma an_absolute_property_would_persist_when_the_danger_is_added:
  fixes calm storm :: "'situation"
    and unwilling :: "'situation \<Rightarrow> bool"
  assumes abstracted: "unwilling calm"
    and situated: "\<not> unwilling storm"
  shows "(((\<forall> s t. unwilling s \<longrightarrow> unwilling t)) \<longrightarrow> unwilling storm) \<and> \<not> ((\<forall> s t. unwilling s \<longrightarrow> unwilling t))"
using assms by blast

end
