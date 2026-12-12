theory Aquinas_TheIndividualChargeAndTheGoodOfAWholeCommunity
  imports Aquinas_TheNeedForAGuardianAndTheFreedomOfTheOneGuarded
begin

lemma a_single_officers_power_to_guard_a_group_does_not_determine_the_distribution_of_the_personal_charges:
  fixes guard :: "'agent"
    and first second :: "'person"
    and capable assigned :: "'agent \<Rightarrow> 'person \<Rightarrow> bool"
  assumes "capable guard first \<and> capable guard second"
    "assigned guard first \<and> \<not> assigned guard second"
  shows "(capable guard first \<and> capable guard second \<and> first \<noteq> second) \<and> \<not> (\<forall> a p. capable a p \<longrightarrow> assigned a p)"
  using assms by metis

lemma only_one_guardian_would_follow_from_a_unique_lowest_angel_if_immediate_help_required_having_no_subordinate_whatever:
  fixes bottom :: "'agent"
    and subordinate :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
    and guardsDirectly :: "'agent \<Rightarrow> bool"
  assumes "\<forall> x. x \<noteq> bottom \<longrightarrow> (\<exists> y. subordinate y x)"
    "\<forall> x y. guardsDirectly x \<longrightarrow> \<not> subordinate y x"
  shows "(\<forall> x. guardsDirectly x \<longrightarrow> x = bottom) \<and> (\<forall> x y. guardsDirectly x \<longrightarrow> guardsDirectly y \<longrightarrow> x = y)"
  using assms by metis

lemma equal_natures_of_wards_force_equal_offices_only_if_the_nature_fixes_the_weight_of_the_charge:
  fixes first second :: "'person"
    and nature :: "'person \<Rightarrow> 'genus"
    and charge responsibility :: "'person \<Rightarrow> nat"
  assumes "nature first = nature second"
    "responsibility first < responsibility second"
    "\<forall> x y. responsibility x < responsibility y \<longrightarrow> charge x < charge y"
  shows "(nature first = nature second \<and> charge first < charge second) \<and> \<not> (\<forall> x y. nature x = nature y \<longrightarrow> charge x = charge y)"
  using assms(3)[rule_format, OF assms(2)] assms(1) by (metis less_irrefl)

lemma jeromes_distributive_statement_supplies_a_guard_at_each_birth_without_itself_entailing_a_different_guard_across_all_births:
  fixes people elect guardians :: "nat"
    and assigned birth :: "nat \<Rightarrow> nat"
    and guards :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool"
  assumes "guardians = elect"
    "elect < people"
    "\<forall> p. p < people \<longrightarrow> assigned p < guardians"
    "\<forall> p t. p < people \<longrightarrow> birth p \<le> t \<longrightarrow> guards (assigned p) p t"
  shows "(\<forall> p. p < people \<longrightarrow> guards (assigned p) p (birth p)) \<and> \<not> (\<forall> p q g. p < people \<longrightarrow> q < people \<longrightarrow> guards g p (birth p) \<longrightarrow> guards g q (birth q) \<longrightarrow> p = q)"
  using a_guardian_for_each_soul_from_birth_is_compatible_with_two_people_having_the_same_guardian[where people=people and elect=elect and guardians=guardians and assigned=assigned and birth=birth and guards=guards, OF assms] by blast

lemma when_the_rational_form_of_each_person_persists_a_charge_indexed_by_that_form_distinguishes_persons_with_one_common_nature:
  fixes first second :: "'person"
    and soul :: "'person \<Rightarrow> 'soul"
    and species :: "'person \<Rightarrow> 'kind"
    and guardian :: "'person \<Rightarrow> 'agent"
    and responsibility :: "'agent \<Rightarrow> 'soul"
    and persists :: "'soul \<Rightarrow> bool"
  assumes "species first = species second"
    "soul first \<noteq> soul second"
    "\<forall> p. persists (soul p)"
    "\<forall> p. responsibility (guardian p) = soul p"
  shows "(species first = species second \<and> persists (soul first) \<and> persists (soul second)) \<and> guardian first \<noteq> guardian second"
  using assms by metis

lemma individuals_assigned_to_distinct_personal_charges_can_share_the_same_public_guard:
  fixes first second :: "'person"
    and guardian publicGuard :: "'person \<Rightarrow> 'agent"
    and charge :: "'agent \<Rightarrow> 'person"
  assumes "first \<noteq> second"
    "\<forall> x. charge (guardian x) = x"
    "publicGuard first = publicGuard second"
  shows "(guardian first \<noteq> guardian second \<and> publicGuard first = publicGuard second) \<and> \<not> (\<forall> x y. publicGuard x = publicGuard y \<longrightarrow> guardian x = guardian y)"
  using distinct_personal_charges_require_distinct_guardians_on_the_proposed_assignment[where first=first and second=second and guardianOf=guardian and personalCharge=charge, OF assms(1,2)] assms(3) by blast

lemma an_officer_charged_with_the_public_effects_of_conduct_need_not_have_charge_of_the_hidden_affairs_of_each_member:
  fixes visible hidden :: "'act"
    and concernsAll concernsWard civic personal :: "'act \<Rightarrow> bool"
  assumes "concernsAll visible \<and> concernsWard visible"
    "\<not> concernsAll hidden \<and> concernsWard hidden"
    "\<forall> w. civic w \<longleftrightarrow> concernsAll w"
    "\<forall> w. personal w \<longleftrightarrow> concernsWard w"
  shows "(civic visible \<and> personal visible) \<and> (personal hidden \<and> \<not> civic hidden) \<and> \<not> (\<forall> w. personal w \<longrightarrow> civic w)"
  using assms by blast

lemma an_angel_who_directly_teaches_a_human_can_also_teach_a_subordinate_on_a_different_matter:
  fixes teacher lower human :: "'agent"
    and first second :: "'truth"
    and direct :: "'agent \<Rightarrow> 'agent \<Rightarrow> 'truth \<Rightarrow> bool"
    and subordinate :: "'agent \<Rightarrow> 'agent \<Rightarrow> bool"
  assumes "direct teacher lower first \<and> direct teacher human second"
    "subordinate lower teacher"
    "first \<noteq> second"
  shows "(subordinate lower teacher \<and> direct teacher lower first \<and> direct teacher human second \<and> first \<noteq> second) \<and> \<not> (\<forall> a s t. subordinate s a \<longrightarrow> \<not> direct a human t)"
  using assms by blast

lemma differently_ordered_vocations_can_change_the_dignity_of_a_charge_without_changing_the_nature_of_its_ward:
  fixes first second :: "'person"
    and sharesNature :: "'person \<Rightarrow> 'person \<Rightarrow> bool"
    and vocation :: "'person \<Rightarrow> 'end"
    and rankEnd :: "'end \<Rightarrow> nat"
    and dignity :: "'person \<Rightarrow> nat"
  assumes "sharesNature first second"
    "rankEnd (vocation first) < rankEnd (vocation second)"
    "\<forall> x y. rankEnd (vocation x) < rankEnd (vocation y) \<longrightarrow> dignity x < dignity y"
  shows "(sharesNature first second \<and> dignity first < dignity second) \<and> vocation first \<noteq> vocation second"
  using assms(3)[rule_format, OF assms(2)] assms(1,2) by auto

end
