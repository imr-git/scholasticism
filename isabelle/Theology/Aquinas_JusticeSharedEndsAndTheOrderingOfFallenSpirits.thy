theory Aquinas_JusticeSharedEndsAndTheOrderingOfFallenSpirits
  imports Aquinas_TheThreeSensesOfOrderInTheFallenAngels Lombard_Angelic_Grace_And_Power_Arguments
begin

lemma the_absence_of_personal_justice_excludes_rule_only_if_all_ruling_depends_on_justice_of_the_immediate_ruler:
  fixes ruler spirit :: "'being"
    and just presides :: "'being \<Rightarrow> bool"
    and orderedBy :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "just ruler \<and> orderedBy spirit ruler"
    "\<not> just spirit"
    "presides spirit"
  shows "(\<exists> x. just x \<and> orderedBy spirit x) \<and> \<not> (\<forall> x. presides x \<longrightarrow> just x)"
  using assms by blast

lemma quarrels_over_one_aim_do_not_exclude_coordinated_obedience_in_pursuing_another:
  fixes prize injury :: "'aim"
    and agree quarrel cooperate :: "'aim \<Rightarrow> bool"
  assumes "quarrel prize \<and> \<not> agree prize"
    "agree injury"
    "\<forall> x. agree x \<longrightarrow> cooperate x"
  shows "(quarrel prize \<and> cooperate injury) \<and> prize \<noteq> injury \<and> \<not> (\<forall> x. \<not> cooperate x)"
  using assms by metis

lemma the_penal_loss_of_freedom_only_reverses_natural_precedence_if_every_higher_fault_must_lower_the_office_held:
  fixes higher lower :: "'spirit"
    and office fault misery :: "'spirit \<Rightarrow> nat"
  assumes "office lower < office higher"
    "fault lower < fault higher"
    "\<forall> a b. fault a < fault b \<longrightarrow> misery a < misery b"
  shows "(office lower < office higher \<and> misery lower < misery higher) \<and> \<not> (\<forall> a b. misery a < misery b \<longrightarrow> office b \<le> office a)"
  using assms by (meson not_le)

lemma the_glosss_three_present_superiorities_supply_a_distinct_pair_of_fallen_spirits_and_leave_the_future_question_separate:
  fixes fallen :: "'rank"
    and now later :: "'stage"
    and kind :: "'person \<Rightarrow> 'rank"
    and governs :: "'stage \<Rightarrow> 'person \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "\<forall> k. \<exists> x y. kind x = k \<and> kind y = k \<and> governs now x y"
    "\<forall> x. \<not> governs now x x"
    "\<forall> x y. kind x = kind y \<longrightarrow> \<not> governs later x y"
  shows "(\<exists> x y. kind x = fallen \<and> kind y = fallen \<and> x \<noteq> y \<and> governs now x y) \<and> (\<forall> x y. governs later x y \<longrightarrow> kind x \<noteq> kind y)"
  using the_three_present_orders_attest_distinct_superiors_and_subjects_without_perpetuating_any_case_of_peer_rule[where present=now and final=later and kind=kind and governs=governs, OF assms] by blast

lemma dependence_of_an_operation_on_a_superiors_action_transfers_natural_precedence_to_a_directed_office:
  fixes higher lower :: "'spirit"
    and precedes actionUnder governs :: "'spirit \<Rightarrow> 'spirit \<Rightarrow> bool"
  assumes "precedes higher lower"
    "\<forall> a b. precedes a b \<longrightarrow> actionUnder b a"
    "\<forall> a b. actionUnder b a \<longrightarrow> governs a b"
    "\<forall> a. \<not> governs a a"
  shows "(actionUnder lower higher \<and> governs higher lower) \<and> higher \<noteq> lower"
  using natural_ranking_orders_the_acts_of_fallen_spirits[where higher=higher and lower=lower and naturallyPrecedes=precedes and actionUnder=actionUnder and governs=governs, OF assms(1-3)] assms by metis

lemma the_universal_scope_of_wisdom_reaches_a_fallen_creature_while_leaving_the_particular_form_of_its_government_to_further_argument:
  fixes higher lower :: "'being"
    and creature ordered :: "'being \<Rightarrow> bool"
    and governs :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
  assumes "creature higher \<and> creature lower"
    "\<forall> x. creature x \<longrightarrow> ordered x"
    "governs higher lower \<and> \<not> governs lower higher"
  shows "(ordered higher \<and> ordered lower) \<and> \<not> (\<forall> x y. ordered x \<longrightarrow> ordered y \<longrightarrow> governs x y)"
  using assms by blast

lemma a_just_governing_order_can_assign_a_place_to_an_unjust_spirit_without_making_that_spirit_just:
  fixes god spirit :: "'being"
    and just :: "'being \<Rightarrow> bool"
    and assigns :: "'being \<Rightarrow> 'being \<Rightarrow> bool"
    and justlyPlaced :: "'being \<Rightarrow> bool"
  assumes "just god"
    "assigns god spirit"
    "\<forall> a b. just a \<longrightarrow> assigns a b \<longrightarrow> justlyPlaced b"
    "\<not> just spirit"
  shows "(justlyPlaced spirit \<and> \<not> just spirit) \<and> \<not> (\<forall> x. justlyPlaced x \<longrightarrow> just x)"
  using assms by blast

lemma a_shared_unjust_aim_and_the_greater_strength_of_another_can_explain_obedience_without_friendship:
  fixes follower leader :: "'agent"
    and seeksWickedEnd sinner :: "'agent \<Rightarrow> bool"
    and power :: "'agent \<Rightarrow> nat"
    and obeys friend :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "seeksWickedEnd follower \<and> seeksWickedEnd leader"
    "sinner leader \<and> sinner follower"
    "power follower < power leader"
    "\<forall> a b. seeksWickedEnd a \<longrightarrow> seeksWickedEnd b \<longrightarrow> power a < power b \<longrightarrow> obeys a b"
    "\<not> friend follower leader"
  shows "(obeys follower leader \<and> \<not> friend follower leader) \<and> \<not> (\<forall> a b. a \<noteq> b \<longrightarrow> sinner a \<longrightarrow> sinner b \<longrightarrow> power a < power b)"
  using assms by (metis less_asym)

lemma presiding_in_evil_can_add_to_misery_while_the_natural_ranking_of_humans_and_angels_is_compared_on_different_premises:
  fixes higher lower humanOne humanTwo :: "'being"
    and nature wrong misery :: "'being \<Rightarrow> nat"
  assumes "nature lower < nature higher"
    "nature humanOne = nature humanTwo"
    "wrong lower < wrong higher"
    "\<forall> a b. wrong a < wrong b \<longrightarrow> misery a < misery b"
  shows "(nature humanOne = nature humanTwo \<and> nature lower < nature higher) \<and> misery lower < misery higher \<and> \<not> (\<forall> a b. nature a < nature b \<longrightarrow> misery b \<le> misery a)"
  using assms by (meson not_le)

end
