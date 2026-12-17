theory Ministerial_Fault_And_The_Different_Efficacies_Of_Prayer
  imports Distributing_The_Gift_And_Sharing_In_Ones_Offering
begin

lemma jeromes_rebuke_of_a_stained_priest_reaches_inability_only_if_disqualification_from_approaching_removes_consecrating_power:
  fixes priest :: "'p"
    and stained forbidden unable :: "'p \<Rightarrow> bool"
  assumes "stained priest"
    "\<forall> p. stained p \<longrightarrow> forbidden p"
    "\<forall> p. forbidden p \<longrightarrow> unable p"
  shows "unable priest"
  using assms by blast

lemma a_priest_can_lack_the_worthiness_to_approach_and_still_accomplish_the_sacrament_if_he_does_approach:
  fixes priest :: "'p"
    and ordained sinful mayApproach effects :: "'p \<Rightarrow> bool"
  assumes "ordained priest"
    "sinful priest"
    "\<forall> p. sinful p \<longrightarrow> \<not> mayApproach p"
    "\<forall> p. ordained p \<longrightarrow> effects p"
  shows "(effects priest \<and> \<not> mayApproach priest) \<and> \<not> (\<forall> p. effects p \<longrightarrow> mayApproach p)"
  using assms by blast

lemma the_argument_from_damascene_and_gelasius_requires_taking_the_unworthiness_of_the_ministers_petition_to_exclude_the_spirits_action:
  fixes priest :: "'p"
    and sinful spiritActs effects :: "'p \<Rightarrow> bool"
  assumes "sinful priest"
    "\<forall> p. sinful p \<longrightarrow> \<not> spiritActs p"
    "\<forall> p. effects p \<longrightarrow> spiritActs p"
  shows "\<not> effects priest"
  using assms by blast

lemma excluding_the_priests_merit_as_ground_of_the_spirits_action_leaves_open_the_power_of_the_one_he_represents:
  fixes priest :: "'p"
    and personalMerit bearsCommission effect :: "'p \<Rightarrow> bool"
  assumes "\<not> personalMerit priest"
    "bearsCommission priest"
    "\<forall> p. bearsCommission p \<longrightarrow> effect p"
  shows "effect priest \<and> \<not> (\<forall> p. effect p \<longrightarrow> personalMerit p)"
  using assms by blast

lemma an_unrestricted_reading_of_malachis_curse_denies_efficacy_of_the_blessing_despite_the_ministers_utterance:
  fixes blessing :: "'b"
    and threatened uttered effective :: "'b \<Rightarrow> bool"
  assumes "uttered blessing"
    "threatened blessing"
    "\<forall> b. threatened b \<longrightarrow> \<not> effective b"
  shows "\<not> effective blessing \<and> \<not> (\<forall> b. uttered b \<longrightarrow> effective b)"
  by (rule the_strong_reading_of_malachis_curse_excludes_the_efficacy_of_the_blessing_under_dispute[where attempt=blessing and underThreat=threatened and proclaimed=uttered and effective=effective, OF assms(1-3)])

lemma a_blessing_considered_as_the_ministers_act_and_as_christs_instrument_admits_two_distinct_evaluations:
  fixes blessing :: "'a"
    and ministerWillsBad christWorks blameworthy efficacious :: "'a \<Rightarrow> bool"
  assumes "ministerWillsBad blessing"
    "christWorks blessing"
    "\<forall> a. ministerWillsBad a \<longrightarrow> blameworthy a"
    "\<forall> a. christWorks a \<longrightarrow> efficacious a"
  shows "(blameworthy blessing \<and> efficacious blessing) \<and> \<not> (\<forall> a. blameworthy a \<longrightarrow> \<not> efficacious a)"
  using assms by blast

lemma the_sacrament_can_have_equal_sanctity_in_two_ecclesial_celebrations_whose_ministers_differ:
  fixes first second :: "'a"
    and christ :: "'p"
    and principal priest :: "'a \<Rightarrow> 'p"
    and sanctity :: "'a \<Rightarrow> 'q"
    and source :: "'p \<Rightarrow> 'q"
    and inChurch :: "'a \<Rightarrow> bool"
  assumes "inChurch first"
    "inChurch second"
    "\<forall> a. inChurch a \<longrightarrow> principal a = christ"
    "priest first \<noteq> priest second"
    "\<forall> a. sanctity a = source (principal a)"
  shows "sanctity first = sanctity second \<and> priest first \<noteq> priest second"
  by (rule within_the_church_unequal_ministers_do_not_vary_the_sanctity_of_their_eucharistic_offering[where goodAct=first and badAct=second and christ=christ and principal=principal and priest=priest and sanctity=sanctity and source=source and inCommunion=inChurch, OF assms(1-5)])

lemma pauls_assurance_of_his_ministry_without_assurance_of_justification_blocks_identification_of_the_two_titles_in_his_self_assessment:
  fixes paul :: "'p"
    and knowsMinistry knowsJustification :: "'p \<Rightarrow> bool"
  assumes "knowsMinistry paul"
    "\<not> knowsJustification paul"
  shows "(knowsMinistry paul \<and> \<not> knowsJustification paul) \<and> \<not> (\<forall> p. knowsMinistry p \<longrightarrow> knowsJustification p)"
  using assms by blast

lemma the_hidden_work_of_one_spirit_excludes_the_ministers_unequal_merits_as_a_measure_of_the_sanctity_of_the_rite:
  fixes first second :: "'a"
    and spirit :: "'p"
    and source minister :: "'a \<Rightarrow> 'p"
    and merit :: "'p \<Rightarrow> 'm"
    and sanctity :: "'a \<Rightarrow> 'q"
    and power :: "'p \<Rightarrow> 'q"
  assumes "source first = spirit"
    "source second = spirit"
    "\<forall> a. sanctity a = power (source a)"
    "merit (minister first) \<noteq> merit (minister second)"
  shows "sanctity first = sanctity second \<and> \<not> (\<forall> a b. sanctity a = sanctity b \<longrightarrow> merit (minister a) = merit (minister b))"
  by (rule unequal_ministerial_merit_cannot_measure_the_sanctity_of_each_rite_whose_principal_is_the_same_spirit[where a=first and b=second and spirit=spirit and source=source and minister=minister and merit=merit and sanctity=sanctity and sacredPower=power, OF assms(1-4)])

lemma equality_of_the_divine_sacrament_does_not_force_equality_with_respect_to_a_personal_prayer:
  fixes first second :: "'a"
    and sacred personal :: "'a \<Rightarrow> 'v"
  assumes "sacred first = sacred second"
    "personal first \<noteq> personal second"
  shows "\<not> (\<forall> a b. sacred a = sacred b \<longrightarrow> personal a = personal b)"
  using assms by blast

lemma the_baptismal_comparison_extends_to_the_value_of_the_whole_mass_only_if_its_prayers_share_the_same_basis_as_its_sacramental_effect:
  fixes first second :: "'a"
    and sacrament whole :: "'a \<Rightarrow> 'v"
  assumes "sacrament first = sacrament second"
    "\<forall> a b. sacrament a = sacrament b \<longrightarrow> whole a = whole b"
  shows "whole first = whole second"
  using assms by blast

lemma a_comparison_of_baptism_and_the_eucharist_in_sacramental_effect_does_not_identify_the_scope_of_their_liturgical_petitions:
  fixes baptism meal :: "'r"
    and samePrincipal :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and solemnIntercession :: "'r \<Rightarrow> bool"
  assumes "samePrincipal baptism meal"
    "\<not> solemnIntercession baptism \<and> solemnIntercession meal"
  shows "samePrincipal baptism meal \<and> \<not> (\<forall> r s. samePrincipal r s \<longrightarrow> (solemnIntercession r \<longleftrightarrow> solemnIntercession s))"
  using assms by blast

lemma the_reductio_from_good_better_and_bad_assumes_that_every_change_in_personal_merit_transfers_to_the_same_evaluation_of_the_mystery:
  fixes priest :: "'p"
    and evilPerson evilMystery :: "'p \<Rightarrow> bool"
  assumes "evilPerson priest"
    "\<not> evilMystery priest"
  shows "\<not> (\<forall> p. evilPerson p \<longrightarrow> evilMystery p)"
  using assms by blast

lemma the_communication_of_a_members_good_through_charity_does_not_communicate_his_private_guilt_to_every_other_member:
  fixes neighbor :: "'p"
    and sharesGood consents sharesGuilt :: "'p \<Rightarrow> bool"
  assumes "sharesGood neighbor"
    "\<not> consents neighbor"
    "\<forall> p. sharesGuilt p \<longrightarrow> consents p"
  shows "(sharesGood neighbor \<and> \<not> sharesGuilt neighbor) \<and> \<not> (\<forall> p. sharesGood p \<longrightarrow> sharesGuilt p)"
  using assms by blast

lemma the_canon_linking_greater_worthiness_to_a_petition_being_heard_supplies_a_comparison_of_intercessors:
  fixes first second :: "'p"
    and worthier moreReadilyHeard :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "worthier first second"
    "\<forall> p q. worthier p q \<longrightarrow> moreReadilyHeard p q"
  shows "moreReadilyHeard first second"
  using assms by blast

lemma a_mass_offered_by_a_personally_unworthy_minister_can_retain_both_sacramental_value_and_the_public_intercession_of_the_church:
  fixes good bad :: "'a"
    and sacramental :: "'a \<Rightarrow> 'q"
    and churchPrayer personalFruit retainedOffice :: "'a \<Rightarrow> bool"
  assumes "sacramental good = sacramental bad"
    "retainedOffice bad"
    "\<forall> a. retainedOffice a \<longrightarrow> churchPrayer a"
    "personalFruit good \<and> \<not> personalFruit bad"
  shows "(sacramental good = sacramental bad \<and> churchPrayer bad \<and> \<not> personalFruit bad) \<and> \<not> (\<forall> a. churchPrayer a \<longrightarrow> personalFruit a)"
  using assms by blast

end
