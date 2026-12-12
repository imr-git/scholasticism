theory Concord_Disagreement_And_Vainglory_Disputed
  imports Consent_And_The_Progress_Of_Envy_Disputed Charity_And_Discord
begin

lemma a_neighbors_preference_taken_alone_need_not_impose_a_rule_on_another_will:
  fixes dissentsFromNeighbor violatesPrimaryRule sinful :: "'p \<Rightarrow> bool"
    and dissenter :: "'p"
  assumes "dissentsFromNeighbor dissenter"
    "\<not> violatesPrimaryRule dissenter"
    "\<forall> p. sinful p \<longrightarrow> violatesPrimaryRule p"
  shows "\<exists> p. dissentsFromNeighbor p \<and> \<not> sinful p"
  using assms by blast

lemma pauls_speech_in_acts_twenty_three_tests_the_claim_that_producing_any_disagreement_is_wrong:
  fixes producesDisagreement wrongful :: "'a \<Rightarrow> bool"
    and testimony :: "'a"
  assumes "producesDisagreement testimony"
    "\<not> wrongful testimony"
  shows "\<not> (\<forall> a. producesDisagreement a \<longrightarrow> wrongful a)"
  using assms by blast

lemma the_disagreement_of_paul_and_barnabas_exposes_the_scope_of_the_generalization_about_disagreement:
  fixes disagreement actOfSaint mortal :: "'a \<Rightarrow> bool"
    and dispute :: "'a"
  assumes "disagreement dispute \<and> actOfSaint dispute"
    "\<forall> a. actOfSaint a \<longrightarrow> \<not> mortal a"
  shows "\<not> (\<forall> a. disagreement a \<longrightarrow> mortal a)"
  using assms by blast

lemma the_opposing_argument_reads_galatians_exclusion_from_the_kingdom_as_a_sign_of_mortal_fault:
  fixes dissension excludes mortal :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. dissension a \<longrightarrow> excludes a"
    "\<forall> a. excludes a \<longrightarrow> mortal a"
  shows "\<forall> a. dissension a \<longrightarrow> mortal a"
  using assms by blast

lemma agreement_with_a_neighbor_binds_derivatively_when_the_neighbor_adheres_to_the_divine_rule:
  fixes adheresToGod :: "'p \<Rightarrow> bool"
    and wills :: "'p \<Rightarrow> 'g"
    and commanded :: "'g \<Rightarrow> bool"
    and rejects :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and departsFromDivineRule :: "'p \<Rightarrow> bool"
    and neighbor dissenter :: "'p"
  assumes "adheresToGod neighbor"
    "rejects dissenter (wills neighbor)"
    "\<forall> p. adheresToGod p \<longrightarrow> commanded (wills p)"
    "\<forall> p g. commanded g \<longrightarrow> rejects p g \<longrightarrow> departsFromDivineRule p"
  shows "departsFromDivineRule dissenter"
  using assms by blast

lemma the_unity_disrupted_in_acts_can_be_distinguished_from_the_unity_proverbs_commands_us_to_preserve:
  fixes devotedToGood joinedInEvil preserve mayDisrupt :: "'u \<Rightarrow> bool"
    and brotherhood faction :: "'u"
  assumes "devotedToGood brotherhood"
    "joinedInEvil faction"
    "\<forall> u. devotedToGood u \<longrightarrow> preserve u"
    "\<forall> u. joinedInEvil u \<longrightarrow> mayDisrupt u"
  shows "preserve brotherhood \<and> mayDisrupt faction"
  using assms by blast

lemma paul_and_barnabas_can_seek_a_common_good_while_judging_the_means_differently:
  fixes aimsAt :: "'p \<Rightarrow> 'e"
    and judgesMeans :: "'p \<Rightarrow> 'm"
    and paul barnabas :: "'p"
  assumes "aimsAt paul = aimsAt barnabas"
    "judgesMeans paul \<noteq> judgesMeans barnabas"
  shows "\<not> (\<forall> x y. aimsAt x = aimsAt y \<longrightarrow> judgesMeans x = judgesMeans y)"
  using assms by (rule disagreement_in_opinion_can_leave_concord_of_wills_intact)

lemma proverbs_on_quarrels_excludes_vainglory_as_another_source_only_if_every_quarrel_and_discord_share_a_unique_cause:
  fixes causesDiscord :: "'v \<Rightarrow> bool"
    and anger vainglory :: "'v"
  assumes "causesDiscord anger"
    "anger \<noteq> vainglory"
    "\<forall> v w. causesDiscord v \<longrightarrow> causesDiscord w \<longrightarrow> v = w"
  shows "\<not> causesDiscord vainglory"
  using assms by blast

lemma the_objection_from_augustine_associates_the_separation_in_discord_with_envys_divisive_effect:
  fixes separates sourcesDiscord :: "'v \<Rightarrow> bool"
    and envy :: "'v"
  assumes "separates envy"
    "\<forall> v. separates v \<longrightarrow> sourcesDiscord v"
  shows "sourcesDiscord envy"
  using assms by blast

lemma the_objection_from_a_divided_kingdom_requires_destructive_consequences_to_indicate_a_capital_source:
  fixes dividesEnterprise bringsDownGoods capital :: "'v \<Rightarrow> bool"
    and discord :: "'v"
  assumes "dividesEnterprise discord"
    "\<forall> v. dividesEnterprise v \<longrightarrow> bringsDownGoods v"
    "\<forall> v. bringsDownGoods v \<longrightarrow> capital v"
  shows "capital discord"
  using assms by blast

lemma gregorys_genealogy_places_discord_among_the_effects_of_vainglory:
  fixes daughterOf arisesFrom :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and discord vainglory :: "'v"
  assumes "daughterOf discord vainglory"
    "\<forall> x y. daughterOf x y \<longrightarrow> arisesFrom x y"
  shows "arisesFrom discord vainglory"
  using assms by blast

lemma the_quarrel_and_the_rupture_of_wills_can_have_different_immediate_sources:
  fixes privateFirst refusesCommon agrees angry quarrels :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "privateFirst person"
    "\<forall> p. privateFirst p \<longrightarrow> refusesCommon p"
    "\<forall> p. agrees p \<longrightarrow> \<not> refusesCommon p"
    "angry person"
    "\<forall> p. angry p \<longrightarrow> quarrels p"
  shows "\<not> agrees person \<and> quarrels person"
proof (rule conjI)
  from assms(1-3) show "\<not> agrees person" by (rule inordinate_private_preference_can_fracture_concord)
  from assms(4,5) show "quarrels person" by blast
qed

lemma the_end_of_discord_and_the_starting_point_of_separation_assign_sources_under_different_respects:
  fixes grounds :: "'v \<Rightarrow> 'r"
    and prior :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and principalOver :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and envy vainglory :: "'v"
    and departure destination :: "'r"
  assumes "grounds envy = departure"
    "grounds vainglory = destination"
    "prior destination departure"
    "\<forall> v w. prior (grounds v) (grounds w) \<longrightarrow> principalOver v w"
  shows "principalOver vainglory envy"
  using assms by metis

lemma loss_of_a_whole_by_division_can_follow_without_any_new_fault_being_generated:
  fixes breaksJointWork :: "'v \<Rightarrow> bool"
    and generatesNewFault :: "'v \<Rightarrow> 'f \<Rightarrow> bool"
    and division :: "'v"
  assumes "breaksJointWork division"
    "\<forall> f. \<not> generatesNewFault division f"
  shows "\<not> (\<forall> v. breaksJointWork v \<longrightarrow> (\<exists> f. generatesNewFault v f))"
  using assms by blast

end
