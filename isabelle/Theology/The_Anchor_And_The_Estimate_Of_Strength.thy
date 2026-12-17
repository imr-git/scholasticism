theory The_Anchor_And_The_Estimate_Of_Strength
  imports What_Practice_And_Defeat_Can_Teach
begin

datatype youthful_ground = LongerFuture | BodilyArdor | UnconsideredObstacles
definition attributed_to_youth :: "youthful_ground \<Rightarrow> bool" where "attributed_to_youth g = True"
definition attributed_to_wine :: "youthful_ground \<Rightarrow> bool" where "attributed_to_wine g = (g \<noteq> LongerFuture)"

lemma the_two_explanations_shared_with_wine_leave_the_temporal_explanation_specific_to_youth:
  shows "(\<forall>g. attributed_to_wine g \<longrightarrow> attributed_to_youth g) \<and>
    (\<forall>g. attributed_to_wine g = (g = BodilyArdor \<or> g = UnconsideredObstacles)) \<and>
    (attributed_to_youth LongerFuture \<and> \<not> attributed_to_wine LongerFuture)"
  unfolding attributed_to_wine_def attributed_to_youth_def by (auto, metis youthful_ground.exhaust)

lemma a_shorter_elapsed_life_leaves_more_of_a_common_span_ahead:
  fixes young older span :: nat
  assumes "young < older" "older \<le> span"
  shows "young < older \<and> span - older < span - young"
  using assms by arith

lemma the_reported_bodily_account_reaches_readiness_without_guaranteeing_success:
  fixes warm abundant expanded ready succeeds :: "'p \<Rightarrow> bool"
  assumes "warm p" "\<And>x. warm x \<Longrightarrow> abundant x" "\<And>x. abundant x \<Longrightarrow> expanded x"
    "\<And>x. expanded x \<Longrightarrow> ready x" "\<not> succeeds p"
  shows "(expanded p \<and> ready p) \<and> \<not> (\<forall>x. ready x \<longrightarrow> succeeds x)"
  using assms by blast

lemma the_inexperienced_persons_firm_estimate_can_coexist_with_actual_weakness:
  fixes inexperienced expects interested hopes hasPower :: "'p \<Rightarrow> bool"
  assumes untried: "inexperienced y" and aim: "interested y" and weak: "\<not> hasPower y"
    and optimism: "\<forall>p. inexperienced p \<longrightarrow> expects p" and move: "\<forall>p. interested p \<longrightarrow> expects p \<longrightarrow> hopes p"
  shows "(expects y \<and> hopes y \<and> \<not> hasPower y) \<and> \<not> (\<forall>p. hopes p \<longrightarrow> hasPower p)"
  using inexperience_can_raise_expectation[OF untried aim optimism move] untried optimism weak by blast

lemma a_changeable_estimate_of_success_differs_from_reliance_on_an_irrevocable_promise:
  fixes expects relies secure :: "'t \<Rightarrow> bool"
  assumes "expects early" "\<not> expects late" "\<And>t. relies t" "\<And>t. relies t \<Longrightarrow> secure t"
  shows "(expects early \<and> \<not> expects late) \<and> (secure early \<and> secure late) \<and> early \<noteq> late"
  using assms by blast

lemma lack_of_experience_contributes_to_hope_only_where_the_omitted_knowledge_would_check_it:
  fixes knowsLimit estimates hopes :: "'p \<Rightarrow> bool"
  assumes check: "\<And>p. knowsLimit p \<Longrightarrow> \<not> estimates p" and hope: "\<And>p. hopes p \<Longrightarrow> estimates p"
    and attempt: "hopes rash" and unaware: "\<not> knowsLimit uninterested" and quiet: "\<not> hopes uninterested"
  shows "(estimates rash \<and> \<not> knowsLimit rash) \<and> (\<not> knowsLimit uninterested \<and> \<not> hopes uninterested) \<and>
    \<not> (\<forall>p. \<not> knowsLimit p \<longrightarrow> hopes p)"
  using ignorance_can_remove_a_check_without_being_a_sufficient_cause_of_hope[where knowsLimit=knowsLimit and estimates=estimates and hopes=hopes and rash=rash and indifferent=uninterested, OF check hope attempt unaware quiet] hope attempt unaware quiet by blast

end
