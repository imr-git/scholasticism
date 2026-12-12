theory The_Cause_Of_An_Act_And_The_Absence_Of_Its_Rule
  imports Moral_Sin_Causes Aquinas_TheGoodAgentTheDefectiveActAndTheIncidentalEffect The_Measure_Of_Deliberation_And_The_Revealed_Resurrection
begin

lemma denying_a_cause_to_the_evil_of_fault_excludes_a_cause_of_the_act_only_if_every_explanation_of_the_act_is_an_explanation_of_its_evil_as_such:
  fixes explainsDeed explainsEvil :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. \<not> explainsEvil c"
    "\<forall> c. explainsDeed c \<longrightarrow> explainsEvil c"
  shows "\<not> (\<exists> c. explainsDeed c)"
  using assms by blast

lemma attributing_the_positive_act_and_its_disorder_to_different_respects_explains_how_the_composite_can_have_a_cause:
  fixes choice :: "'a"
    and chosenGood lacksRule positive disordered aimsAtDisorder :: "'a \<Rightarrow> bool"
  assumes "chosenGood choice"
    "lacksRule choice"
    "\<not> aimsAtDisorder choice"
    "\<forall> x. chosenGood x \<longrightarrow> positive x"
    "\<forall> x. positive x \<longrightarrow> lacksRule x \<longrightarrow> disordered x"
  shows "(positive choice \<and> disordered choice) \<and> \<not> (\<forall> a. positive a \<longrightarrow> disordered a \<longrightarrow> aimsAtDisorder a)"
proof -
  note h = a_positive_act_and_its_disorder_have_different_causal_accounts[where chosenGood=chosenGood and guidanceMissing=lacksRule and positiveAct=positive and disordered=disordered and intendsDisorder=aimsAtDisorder and a=choice, OF assms(1-5)]
  from h show ?thesis by blast
qed

lemma the_necessitarian_definition_of_cause_would_make_a_voluntary_fault_causeless:
  fixes fault :: "'a"
    and voluntary caused necessitated :: "'a \<Rightarrow> bool"
  assumes "voluntary fault"
    "\<forall> a. caused a \<longrightarrow> necessitated a"
    "\<forall> a. voluntary a \<longrightarrow> \<not> necessitated a"
  shows "\<not> caused fault"
  using assms by blast

lemma a_cause_blocked_in_one_case_and_unimpeded_in_another_does_not_guarantee_its_effect_wherever_it_is_present:
  fixes blocked openCase :: "'a"
    and causePresent impeded occurs :: "'a \<Rightarrow> bool"
  assumes "(causePresent blocked \<and> impeded blocked) \<and> (causePresent openCase \<and> \<not> impeded openCase)"
    "\<forall> a. impeded a \<longrightarrow> \<not> occurs a"
    "\<forall> a. causePresent a \<longrightarrow> \<not> impeded a \<longrightarrow> occurs a"
  shows "(\<not> occurs blocked \<and> occurs openCase) \<and> \<not> (\<forall> a. causePresent a \<longrightarrow> occurs a)"
  using assms by blast

lemma the_tree_and_fruit_objection_excludes_every_first_cause_of_fault_if_the_good_and_both_kinds_of_evil_are_all_excluded:
  fixes good penalty previousFault causesFirst :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. good c \<or> penalty c \<or> previousFault c"
    "\<forall> c. good c \<longrightarrow> \<not> causesFirst c"
    "\<forall> c. penalty c \<longrightarrow> \<not> causesFirst c"
    "\<forall> c. previousFault c \<longrightarrow> \<not> causesFirst c"
  shows "\<not> (\<exists> c. causesFirst c)"
  using assms by blast

lemma a_first_choice_without_the_rule_does_not_require_a_prior_fault_in_the_will_that_was_not_yet_acting:
  fixes idle choice :: "'a"
    and acts attends culpable punished :: "'a \<Rightarrow> bool"
  assumes "\<not> acts idle \<and> acts choice"
    "\<not> attends idle \<and> \<not> attends choice"
    "\<forall> t. culpable t \<longleftrightarrow> acts t \<and> \<not> attends t"
    "\<not> punished idle"
  shows "((\<not> culpable idle \<and> \<not> punished idle) \<and> culpable choice) \<and> \<not> (\<forall> t. \<not> attends t \<longrightarrow> culpable t)"
proof -
  note h = failure_to_consider_a_rule_can_precede_action_without_itself_constituting_the_fault_of_acting_without_the_rule[where idle=idle and choice=choice and acts=acts and attends=attends and culpable=culpable, OF assms(1-3)]
  from h assms(4) show ?thesis by blast
qed

lemma the_general_causal_premise_in_eliphazs_speech_applies_to_sin_as_something_done_but_does_not_identify_the_cause_of_a_sufferers_adversity:
  fixes fault adversity :: "'a"
    and personalFault :: "'c \<Rightarrow> bool"
    and happens :: "'a \<Rightarrow> bool"
    and explains :: "'c \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "happens fault"
    "happens adversity"
    "\<forall> a. happens a \<longrightarrow> (\<exists> c. explains c a)"
    "\<forall> c. explains c adversity \<longrightarrow> \<not> personalFault c"
  shows "(\<exists> c. explains c fault) \<and> (\<exists> c. explains c adversity \<and> \<not> personalFault c) \<and> \<not> (\<forall> a. happens a \<longrightarrow> (\<exists> c. explains c a \<and> personalFault c))"
  using assms by blast

lemma the_intended_heat_and_incidental_loss_of_cold_supply_the_model_for_a_changeable_good_chosen_with_an_unintended_privation_of_order:
  fixes fire heat lossOfCold :: "'k"
    and induces aims entails :: "'k \<Rightarrow> 'k \<Rightarrow> bool"
    and goodChosen ruleMissing act disorder aimsAtDisorder :: "bool"
  assumes "induces fire heat \<and> aims fire heat"
    "entails heat lossOfCold"
    "\<forall> x. \<not> aims x lossOfCold"
    "goodChosen \<and> ruleMissing \<and> \<not> aimsAtDisorder"
    "goodChosen \<longrightarrow> act"
    "act \<longrightarrow> ruleMissing \<longrightarrow> disorder"
  shows "((\<exists> x f. induces x f \<and> aims x f \<and> entails f lossOfCold) \<and> heat \<noteq> lossOfCold) \<and> (act \<and> disorder \<and> \<not> aimsAtDisorder)"
proof -
  note h = an_intended_effect_entailing_a_loss_supplies_an_incidental_explanation_even_when_no_agent_aims_at_that_loss[where agent=fire and form=heat and loss=lossOfCold and induces=induces and aims=aims and entails=entails, OF assms(1-3)]
  from h assms(4-6) show ?thesis by blast
qed

end
