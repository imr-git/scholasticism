theory Causes_And_Inseparable_Effects_In_Penitential_Remission
  imports The_Grounds_Of_Liability_And_The_Remnants_Of_Habit
begin

lemma exclusion_of_human_acts_from_all_roles_in_remission_would_exclude_every_act_springing_from_the_virtue_of_penance:
  fixes penitential human contributes :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. penitential a \<longrightarrow> human a"
    "\<forall> a. human a \<longrightarrow> \<not> contributes a"
  shows "\<forall> a. penitential a \<longrightarrow> \<not> contributes a"
  using assms by blast

lemma operative_grace_can_produce_the_free_rejection_of_sin_alongside_remission_in_the_same_justification:
  fixes person :: "'p"
    and justification divineMotion freeMotion arrival infusion faith detestation remission :: "'p \<Rightarrow> bool"
  assumes "justification person"
    "\<forall> p. justification p \<longrightarrow> divineMotion p \<and> freeMotion p \<and> arrival p"
    "\<forall> p. divineMotion p \<longrightarrow> infusion p"
    "\<forall> p. freeMotion p \<longrightarrow> faith p \<and> detestation p"
    "\<forall> p. arrival p \<longrightarrow> remission p"
  shows "(faith person \<and> detestation person \<and> remission person) \<and> \<not> (\<forall> p. remission p \<longrightarrow> \<not> detestation p)"
proof -
  have h: "infusion person \<and> faith person \<and> detestation person \<and> remission person" by (rule the_four_elements_follow_from_mover_recipient_and_terminus[where a=person and justification=justification and divineMotion=divineMotion and freeMotion=freeMotion and arrival=arrival and infusion=infusion and faith=faith and detestation=detestation and remission=remission, OF assms(1-5)])
  from h show ?thesis by blast
qed

lemma an_argument_from_the_rank_of_another_virtue_needs_a_monotonic_rule_for_attribution_of_an_effect:
  fixes penance higherVirtue :: "'v"
    and higher :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and attributed :: "'v \<Rightarrow> bool"
  assumes "higher higherVirtue penance"
    "\<not> attributed higherVirtue"
    "\<forall> a b. higher a b \<longrightarrow> attributed b \<longrightarrow> attributed a"
  shows "\<not> attributed penance"
  using assms by blast

lemma the_acts_of_faith_and_penance_in_justification_allow_further_attribution_to_formed_faith_and_charity:
  fixes penance faith charity :: "'v"
    and contributes :: "'v \<Rightarrow> bool"
    and prior :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
  assumes "contributes penance"
    "prior faith penance \<and> prior charity penance"
    "\<forall> x y. prior x y \<longrightarrow> contributes y \<longrightarrow> contributes x"
  shows "contributes penance \<and> contributes faith \<and> contributes charity"
  using assms by blast

lemma exclusive_access_to_the_passion_through_the_sacramental_form_would_exclude_the_act_of_virtue_as_a_contributing_cause:
  fixes act :: "'a"
    and contributes fromPassion formal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. contributes a \<longrightarrow> fromPassion a"
    "\<forall> a. fromPassion a \<longrightarrow> formal a"
    "\<not> formal act"
  shows "\<not> contributes act"
  using assms by blast

lemma the_penitential_act_can_depend_on_the_passion_by_faith_and_by_its_order_to_the_keys:
  fixes act :: "'a"
    and byFaith toKeys fromPassion :: "'a \<Rightarrow> bool"
  assumes "byFaith act"
    "toKeys act"
    "\<forall> a. byFaith a \<longrightarrow> fromPassion a"
    "\<forall> a. toKeys a \<longrightarrow> fromPassion a"
  shows "(byFaith act \<and> fromPassion act) \<and> (toKeys act \<and> fromPassion act)"
  using assms by blast

lemma a_recipient_before_the_new_law_can_exemplify_the_necessity_of_penitence_without_the_later_exterior_administration:
  fixes earlier :: "'p"
    and remitted repents newRite :: "'p \<Rightarrow> bool"
  assumes "remitted earlier"
    "\<not> newRite earlier"
    "\<forall> p. remitted p \<longrightarrow> repents p"
  shows "(repents earlier \<and> \<not> newRite earlier) \<and> \<not> (\<forall> p. remitted p \<longrightarrow> newRite p)"
  using assms by blast

lemma two_inseparable_effects_of_grace_do_not_by_their_inseparability_make_one_the_principal_cause_of_the_other:
  fixes person :: "'p"
    and byGrace pardoned repents :: "'p \<Rightarrow> bool"
    and principallyCauses :: "('p \<Rightarrow> bool) \<Rightarrow> ('p \<Rightarrow> bool) \<Rightarrow> bool"
  assumes "byGrace person"
    "\<forall> p. byGrace p \<longleftrightarrow> pardoned p"
    "\<forall> p. byGrace p \<longrightarrow> repents p"
    "principallyCauses byGrace pardoned"
    "\<not> principallyCauses repents pardoned"
  shows "(pardoned person \<and> repents person) \<and> (\<forall> p. pardoned p \<longrightarrow> repents p) \<and> principallyCauses byGrace pardoned \<and> \<not> principallyCauses repents pardoned"
  using assms by blast

lemma a_penitents_actions_and_the_ministers_absolution_can_contribute_to_one_sacrament_through_matter_and_form:
  fixes penitent priest :: "'a"
    and movedByGod furnishesActs absolves completes givesMatter materially formally :: "'a \<Rightarrow> bool"
  assumes "movedByGod penitent"
    "\<forall> p. movedByGod p \<longrightarrow> furnishesActs p"
    "absolves priest"
    "\<forall> p. absolves p \<longrightarrow> completes p"
    "\<not> givesMatter priest"
    "\<forall> p. furnishesActs p \<longrightarrow> materially p"
    "\<forall> p. completes p \<longrightarrow> formally p"
  shows "(materially penitent \<and> formally priest) \<and> \<not> (\<forall> p. completes p \<longrightarrow> givesMatter p)"
proof -
  have h: "(furnishesActs penitent \<and> completes priest) \<and> \<not> (\<forall>p. completes p \<longrightarrow> givesMatter p)" by (rule the_agent_of_the_interior_inspiration_and_the_minister_who_completes_the_rite_answer_different_questions[where penitent=penitent and priest=priest and movedByGod=movedByGod and furnishesActs=furnishesActs and absolves=absolves and completes=completes and givesMatter=givesMatter, OF assms(1-5)])
  from h assms(6,7) show ?thesis by blast
qed

end
