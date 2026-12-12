theory Fidelity_And_Festal_Rest_Disputed
  imports Peace_Office_And_Intention_Disputed
begin

lemma deuteronomys_requirement_of_a_just_manner_rules_out_an_unjust_means_even_when_the_end_is_called_just:
  fixes justAim unjustMeans justAct :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "justAim caseAtIssue"
    "unjustMeans caseAtIssue"
    "\<forall> a. justAct a \<longrightarrow> \<not> unjustMeans a"
  shows "justAim caseAtIssue \<and> \<not> justAct caseAtIssue"
  using assms by blast

lemma augustines_account_of_fidelity_includes_a_pledge_made_to_an_opponent:
  fixes opponent promiseMade pledgeBinds :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "opponent person"
    "promiseMade person"
    "\<forall> p. promiseMade p \<longrightarrow> pledgeBinds p"
  shows "\<exists> p. opponent p \<and> pledgeBinds p"
  using assms by (rule a_promise_to_an_opponent_still_binds)

lemma including_an_opponent_among_neighbors_brings_that_person_within_the_scope_of_the_golden_rule:
  fixes opponent neighbor owedReciprocity :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. opponent p \<longrightarrow> neighbor p"
    "\<forall> p. neighbor p \<longrightarrow> owedReciprocity p"
  shows "\<forall> p. opponent p \<longrightarrow> owedReciprocity p"
  using assms by blast

lemma augustines_use_of_joshua_functions_as_a_counterinstance_to_an_unrestricted_exegetical_claim:
  fixes fallsUnderReading contradictsNarrative :: "'e \<Rightarrow> bool"
    and passage :: "'e"
  assumes "fallsUnderReading passage"
    "\<not> contradictsNarrative passage"
  shows "\<not> (\<forall> e. fallsUnderReading e \<longrightarrow> contradictsNarrative e)"
  using assms by blast

lemma a_prohibition_of_false_assertion_and_breach_of_faith_does_not_collapse_those_two_faults_into_one:
  fixes statesFalse breaksPledge faithful :: "'a \<Rightarrow> bool"
    and breach :: "'a"
  assumes "\<not> statesFalse breach"
    "breaksPledge breach"
    "\<forall> a. faithful a \<longrightarrow> \<not> breaksPledge a"
  shows "\<exists> a. \<not> statesFalse a \<and> \<not> faithful a"
  using assms by blast

lemma the_objection_from_exodus_treats_the_rest_required_on_a_feast_as_excluding_every_disquieting_activity:
  fixes disturbsRest possibleOnFeast :: "'a \<Rightarrow> bool"
    and activity :: "'a"
  assumes "disturbsRest activity"
    "\<forall> a. possibleOnFeast a \<longrightarrow> \<not> disturbsRest a"
  shows "\<not> possibleOnFeast activity"
  using assms by blast

lemma the_argument_from_isaiah_requires_a_transfer_of_the_rebuke_from_a_fast_to_a_feast:
  fixes censuredOnFast censuredOnFeast :: "'a \<Rightarrow> bool"
    and quarrel :: "'a"
  assumes "censuredOnFast quarrel"
    "\<forall> a. censuredOnFast a \<longrightarrow> censuredOnFeast a"
  shows "censuredOnFeast quarrel"
  using assms by blast

lemma preventing_temporal_loss_cannot_justify_an_intrinsically_disordered_act_under_the_objections_premise:
  fixes intrinsicallyDisordered preventsLoss justifiedByLoss :: "'a \<Rightarrow> bool"
    and caseAtIssue :: "'a"
  assumes "intrinsicallyDisordered caseAtIssue"
    "preventsLoss caseAtIssue"
    "\<forall> a. intrinsicallyDisordered a \<longrightarrow> \<not> justifiedByLoss a"
  shows "preventsLoss caseAtIssue \<and> \<not> justifiedByLoss caseAtIssue"
  using assms by blast

lemma the_citation_from_first_maccabees_has_the_logical_force_of_a_counterexample_to_an_absolute_prohibition:
  fixes onSabbath commended forbiddenByAbsoluteRule :: "'a \<Rightarrow> bool"
    and exampleFromText :: "'a"
  assumes "onSabbath exampleFromText \<and> commended exampleFromText"
    "\<forall> a. commended a \<longrightarrow> \<not> forbiddenByAbsoluteRule a"
  shows "\<not> (\<forall> a. onSabbath a \<longrightarrow> forbiddenByAbsoluteRule a)"
  using assms by blast

lemma an_exception_illustrated_by_healing_on_the_sabbath_does_not_continue_after_the_need_has_ceased:
  fixes urgent exceptionApplies :: "'s \<Rightarrow> bool"
    and afterNeed :: "'s"
  assumes "\<not> urgent afterNeed"
    "\<forall> s. exceptionApplies s \<longrightarrow> urgent s"
  shows "\<not> exceptionApplies afterNeed"
  using assms by (rule a_necessity_exception_ceases_when_its_condition_ceases)

end
