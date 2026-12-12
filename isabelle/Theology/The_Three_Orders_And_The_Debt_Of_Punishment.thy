theory The_Three_Orders_And_The_Debt_Of_Punishment
  imports Moral_Penal_Debt The_Obstacle_The_Departure_And_The_Return
begin

lemma lack_of_intention_excludes_a_proper_effect_only_when_proper_effect_is_measured_from_the_agents_intention:
  fixes debt :: "'e"
    and proper intended :: "'e \<Rightarrow> bool"
  assumes "\<not> intended debt"
    "\<forall> e. proper e \<longrightarrow> intended e"
  shows "\<not> proper debt"
  using assms by blast

lemma liability_can_follow_from_an_acts_disorder_even_when_the_agent_intends_neither_the_disorder_nor_its_penal_consequence:
  fixes act :: "'a"
    and disordered liable intendsDefect intendsDebt :: "'a \<Rightarrow> bool"
  assumes "disordered act"
    "\<forall> a. disordered a \<longrightarrow> liable a"
    "\<not> intendsDefect act \<and> \<not> intendsDebt act"
  shows "(liable act \<and> \<not> intendsDefect act \<and> \<not> intendsDebt act) \<and> \<not> (\<forall> a. liable a \<longrightarrow> intendsDebt a)"
  using assms by blast

lemma treating_the_just_penalty_as_a_good_rules_out_its_direct_production_as_a_good_by_the_moral_fault:
  fixes fault verdict87 :: "'e"
    and evil good :: "'e \<Rightarrow> bool"
    and producesAsGood :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "evil fault"
    "good verdict87"
    "\<forall> x y. evil x \<longrightarrow> good y \<longrightarrow> \<not> producesAsGood x y"
  shows "\<not> producesAsGood fault verdict87"
  using assms by blast

lemma the_just_imposition_and_the_liability_it_answers_can_have_distinct_causes_and_opposite_moral_predications:
  fixes fault debt sentence :: "'e"
    and good evil :: "'e \<Rightarrow> bool"
    and direct occasions :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "direct fault debt"
    "evil debt"
    "good sentence"
    "\<forall> e. good e \<longrightarrow> \<not> evil e"
    "\<forall> x y. direct x y \<longrightarrow> occasions x sentence"
  shows "(direct fault debt \<and> occasions fault sentence) \<and> debt \<noteq> sentence"
  using assms by blast

lemma augustines_disordered_pupil_witnesses_a_penalty_in_the_disordered_mind_itself_before_any_further_judgment_is_considered:
  fixes pupil :: "'p"
    and resistsStudy disordered suffers goodReceived :: "'p \<Rightarrow> bool"
  assumes "resistsStudy pupil"
    "\<forall> p. resistsStudy p \<longrightarrow> disordered p"
    "\<forall> p. disordered p \<longrightarrow> suffers p"
    "goodReceived pupil"
  shows "(suffers pupil \<and> goodReceived pupil) \<and> \<not> (\<forall> p. suffers p \<longrightarrow> \<not> goodReceived p)"
  using assms by blast

lemma one_act_can_ground_distinct_penal_relations_without_either_penalty_having_to_cause_the_other:
  fixes wrong remorse verdict87 :: "'e"
    and grounds :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and rational legal :: "'e \<Rightarrow> bool"
  assumes "rational wrong"
    "legal wrong"
    "\<forall> w. rational w \<longrightarrow> grounds w remorse"
    "\<forall> w. legal w \<longrightarrow> grounds w verdict87"
    "\<not> grounds remorse verdict87"
  shows "(grounds wrong remorse \<and> grounds wrong verdict87) \<and> \<not> (\<forall> w. grounds w remorse \<longrightarrow> grounds w verdict87 \<longrightarrow> grounds remorse verdict87)"
  using assms by blast

lemma pauls_judgment_on_the_worker_of_evil_and_his_denial_of_partiality_apply_the_same_rule_across_two_peoples:
  fixes Jew Greek :: "'p"
    and doesEvil distress :: "'p \<Rightarrow> bool"
  assumes "doesEvil Jew"
    "doesEvil Greek"
    "\<forall> p. doesEvil p \<longrightarrow> distress p"
  shows "(distress Jew \<and> distress Greek) \<and> \<not> (\<forall> p. doesEvil p \<longrightarrow> \<not> distress p)"
  using assms by blast

lemma the_three_orders_can_ground_distinct_debts_in_one_act_without_identifying_conscience_with_the_public_or_divine_judge:
  fixes act :: "'a"
    and reason civil divine :: "'r"
    and violates incurs :: "'a \<Rightarrow> 'r \<Rightarrow> bool"
    and internal :: "'r \<Rightarrow> bool"
  assumes "violates act reason \<and> violates act civil \<and> violates act divine"
    "\<forall> a r. violates a r \<longrightarrow> incurs a r"
    "internal reason"
    "\<not> internal civil"
  shows "(incurs act reason \<and> incurs act civil \<and> incurs act divine) \<and> reason \<noteq> civil"
proof -
 note h = a_violated_order_accounts_for_a_corresponding_debt[where violates=violates and incurs=incurs and a=act and reason=reason and community=civil and divine=divine, OF assms(1,2)]
 from h assms(3,4) show ?thesis by blast
qed

end
