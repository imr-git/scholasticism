theory Aquinas_TheAssailantsPurposeAndTheJusticeOfPermission
  imports Aquinas_DanielAndTheGroundsPresentedByTwoAdvocates
begin

lemma opposite_ends_of_salvation_and_ruin_exclude_one_intention_without_excluding_permission_of_the_assault:
  fixes god assailant :: "'agent"
    and salvation ruin :: "'end"
    and seeks :: "'agent \<Rightarrow> 'end \<Rightarrow> bool"
    and permits :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "seeks god salvation"
    "seeks assailant ruin"
    "\<forall> a. seeks a salvation \<longrightarrow> \<not> seeks a ruin"
    "permits god assailant"
  shows "(permits god assailant \<and> \<not> seeks god ruin) \<and> god \<noteq> assailant \<and> \<not> (\<forall> a b e. permits a b \<longrightarrow> seeks b e \<longrightarrow> seeks a e)"
  using assms by metis

lemma unequal_unaided_strength_cannot_settle_the_fairness_of_a_trial_when_help_counts_toward_the_strength_of_the_defense:
  fixes human foe aid :: "nat"
  assumes "human < foe"
    "foe \<le> human + aid"
  shows "(human < foe \<and> \<not> human + aid < foe) \<and> 0 < aid"
  using assms by arith

lemma a_sufficient_occasion_for_exercise_without_a_tempter_excludes_necessity_but_leaves_room_for_an_added_assault:
  fixes ordinary aggravated :: "'case"
    and exercise tempted :: "'case \<Rightarrow> bool"
  assumes "exercise ordinary \<and> \<not> tempted ordinary"
    "exercise aggravated \<and> tempted aggravated"
  shows "\<not> (\<forall> c. exercise c \<longrightarrow> tempted c) \<and> \<not> (\<forall> c. exercise c \<longrightarrow> \<not> tempted c) \<and> ordinary \<noteq> aggravated"
  using assms by metis

lemma the_existence_of_a_spiritual_adversary_refutes_an_exhaustive_bodily_reading_without_excluding_struggles_with_bodily_desires:
  fixes desire spirit :: "'source"
    and bodily spiritual encountered :: "'source \<Rightarrow> bool"
  assumes "bodily desire \<and> encountered desire"
    "spiritual spirit \<and> encountered spirit"
    "\<forall> x. spiritual x \<longrightarrow> \<not> bodily x"
  shows "(\<exists> x. bodily x \<and> encountered x) \<and> (\<exists> x. spiritual x \<and> encountered x \<and> \<not> bodily x) \<and> \<not> (\<forall> x. encountered x \<longrightarrow> bodily x)"
  using assms by blast

lemma the_envious_assailant_can_supply_the_harmful_design_of_an_act_that_another_orders_toward_the_good_of_the_assailed:
  fixes devil god :: "'agent"
    and trial :: "'event"
    and aimsAtHarm ordersToGood malicious provident :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
  assumes "aimsAtHarm devil trial"
    "ordersToGood god trial"
    "\<forall> a e. aimsAtHarm a e \<longrightarrow> malicious a e"
    "\<forall> a e. ordersToGood a e \<longrightarrow> provident a e"
    "\<not> malicious god trial"
  shows "(malicious devil trial \<and> provident god trial) \<and> god \<noteq> devil \<and> \<not> (\<forall> a e. provident a e \<longrightarrow> malicious a e)"
  using malice_in_the_assailant_differs_from_the_order_of_permission[where devil=devil and god=god and trial=trial and intendsHarm=aimsAtHarm and ordersToGood=ordersToGood and malicious=malicious and provident=provident, OF assms(1-4)] assms(5) by metis

lemma a_spirit_commissioned_to_execute_a_penalty_can_act_out_of_hatred_without_its_hatred_being_the_judges_justice:
  fixes judge spirit :: "'agent"
    and just placedJustly hostile :: "'agent \<Rightarrow> bool"
    and commissions :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "just judge"
    "commissions judge spirit"
    "\<forall> a b. just a \<longrightarrow> commissions a b \<longrightarrow> placedJustly b"
    "\<not> just spirit"
    "hostile spirit"
  shows "(placedJustly spirit \<and> hostile spirit \<and> \<not> just spirit) \<and> judge \<noteq> spirit \<and> \<not> (\<forall> x. placedJustly x \<longrightarrow> just x)"
  using a_just_governing_order_can_assign_a_place_to_an_unjust_spirit_without_making_that_spirit_just[where god=judge and spirit=spirit and just=just and assigns=commissions and justlyPlaced=placedJustly, OF assms(1-4)] assms(1,4,5) by metis

lemma the_forces_revealed_to_elishas_servant_change_his_comparison_of_sides_without_changing_their_prior_presence:
  fixes seenAlly wholeAlly opposing :: "nat"
  assumes "seenAlly < opposing"
    "opposing < wholeAlly"
  shows "(seenAlly < wholeAlly \<and> \<not> wholeAlly \<le> opposing) \<and> seenAlly \<noteq> wholeAlly"
  using assms by arith

lemma a_tempter_can_use_the_desire_that_already_supplies_exercise_without_becoming_its_necessary_source:
  fixes flesh world :: "'source"
    and natural usable madeByTempter :: "'source \<Rightarrow> bool"
  assumes "natural flesh \<and> natural world"
    "usable flesh \<and> usable world"
    "\<forall> x. natural x \<longrightarrow> \<not> madeByTempter x"
  shows "(usable flesh \<and> \<not> madeByTempter flesh) \<and> (usable world \<and> \<not> madeByTempter world) \<and> \<not> (\<forall> x. usable x \<longrightarrow> madeByTempter x)"
  using assms by blast

end
