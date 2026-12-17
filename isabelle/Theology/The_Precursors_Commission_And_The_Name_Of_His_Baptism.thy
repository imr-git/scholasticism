theory The_Precursors_Commission_And_The_Name_Of_His_Baptism
  imports Aquinas_TertiaBaptismAndTemptation Lombard_Institution_And_Prefiguration_Arguments Two_Temple_Precepts_And_The_Meaning_Of_Purification
begin

lemma the_absence_of_a_new_law_from_john_excludes_his_rite_only_if_instituting_any_rite_requires_giving_a_law_of_ones_own:
  fixes john :: "'p"
    and introduces institutesLaw :: "'p \<Rightarrow> bool"
  assumes "\<not> institutesLaw john"
    "\<forall> p. introduces p \<longrightarrow> institutesLaw p"
  shows "\<not> introduces john"
  using assms by blast

lemma johns_preparatory_rite_can_belong_to_christs_law_without_being_a_proper_sacrament_conferring_its_grace:
  fixes john :: "'r"
    and signifies broad proper confers prepares relatedToNewLaw :: "'r \<Rightarrow> bool"
  assumes "signifies john"
    "\<forall> r. signifies r \<longrightarrow> broad r"
    "\<not> confers john"
    "\<forall> r. proper r \<longrightarrow> confers r"
    "prepares john"
    "\<forall> r. prepares r \<longrightarrow> relatedToNewLaw r"
  shows "(prepares john \<and> broad john \<and> \<not> proper john) \<and> relatedToNewLaw john"
proof -
  have rite: "prepares john \<and> broad john \<and> \<not> proper john" by (rule johns_preparatory_washing_is_a_sacrament_in_the_figural_sense[where john=john and signifies=signifies and broad=broad and proper=proper and confers=confers and prepares=prepares, OF assms(1-5)])
  from rite assms(6) show ?thesis by blast
qed

lemma the_practice_of_earlier_prophets_would_decide_johns_task_if_every_prophetic_office_had_the_same_practical_limits:
  fixes john :: "'p"
    and prophet restrictedToEarlierRites introduces :: "'p \<Rightarrow> bool"
  assumes "prophet john"
    "\<forall> p. prophet p \<longrightarrow> restrictedToEarlierRites p"
    "\<forall> p. restrictedToEarlierRites p \<longrightarrow> \<not> introduces p"
  shows "\<not> introduces john"
  using assms by blast

lemma calling_john_a_prophet_leaves_room_for_a_distinct_task_at_the_transition_from_law_to_gospel:
  fixes john :: "'p"
    and prophet atTransition leadsToNewLaw :: "'p \<Rightarrow> bool"
  assumes "prophet john"
    "atTransition john"
    "\<forall> p. atTransition p \<longrightarrow> leadsToNewLaw p"
  shows "(prophet john \<and> leadsToNewLaw john) \<and> \<not> (\<forall> p. prophet p \<longrightarrow> \<not> leadsToNewLaw p)"
  using assms by blast

lemma an_abundance_of_existing_washings_makes_an_additional_washing_superfluous_if_all_such_rites_serve_the_already_met_end:
  fixes john :: "'r"
    and alreadyCovered fitting :: "'r \<Rightarrow> bool"
  assumes "alreadyCovered john"
    "\<forall> r. alreadyCovered r \<longrightarrow> \<not> fitting r"
  shows "\<not> fitting john"
  using assms by blast

lemma two_outward_washings_can_be_distinct_by_their_ends_when_one_includes_a_call_to_repentance:
  fixes vessel john :: "'r"
    and washes callsToRepentance :: "'r \<Rightarrow> bool"
  assumes "washes vessel \<and> \<not> callsToRepentance vessel"
    "washes john \<and> callsToRepentance john"
  shows "(washes vessel \<and> washes john) \<and> vessel \<noteq> john"
  using assms by auto

lemma matthews_account_provides_a_recipient_baptized_by_john_in_the_jordan:
  fixes john recipient :: "'p"
    and jordan :: "'l"
    and comesTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and baptizesAt :: "'p \<Rightarrow> 'p \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "comesTo recipient john"
    "baptizesAt john recipient jordan"
  shows "\<exists> p. comesTo p john \<and> baptizesAt john p jordan"
  using assms by blast

lemma denomination_from_the_human_minister_rules_out_a_divine_origin_only_on_a_general_rule_about_naming:
  fixes rite :: "'r"
    and divineCommission bearsHumanName :: "'r \<Rightarrow> bool"
  assumes "bearsHumanName rite"
    "\<forall> r. divineCommission r \<longrightarrow> \<not> bearsHumanName r"
  shows "\<not> divineCommission rite"
  using assms by blast

lemma john_can_supply_the_outward_effect_for_which_his_washing_is_named_while_the_christian_minister_does_not_supply_the_principal_inward_effect:
  fixes john christian :: "'r"
    and ministerGivesPrincipal namedForMinister :: "'r \<Rightarrow> bool"
  assumes "ministerGivesPrincipal john"
    "\<not> ministerGivesPrincipal christian"
    "\<forall> r. namedForMinister r \<longleftrightarrow> ministerGivesPrincipal r"
  shows "(namedForMinister john \<and> \<not> namedForMinister christian) \<and> john \<noteq> christian"
  using assms by auto

lemma johns_lack_of_personal_miracles_excludes_a_divine_mission_only_if_confirmation_requires_miracles_by_that_same_person:
  fixes john :: "'p"
    and sent worksSign :: "'p \<Rightarrow> bool"
  assumes "\<not> worksSign john"
    "\<forall> p. sent p \<longrightarrow> worksSign p"
  shows "\<not> sent john"
  using assms by blast

lemma christs_signs_can_confirm_johns_preparatory_teaching_without_john_performing_such_signs_himself:
  fixes john christ :: "'p"
    and worksSign confirmed :: "'p \<Rightarrow> bool"
    and pointsTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "pointsTo john christ"
    "worksSign christ"
    "\<forall> p q. pointsTo p q \<longrightarrow> worksSign q \<longrightarrow> confirmed p"
    "\<not> worksSign john"
  shows "confirmed john \<and> \<not> (\<forall> p. confirmed p \<longrightarrow> worksSign p)"
  using assms by blast

lemma absence_of_a_general_scriptural_precept_excludes_a_divine_institution_only_if_every_such_institution_is_generally_prescribed:
  fixes john :: "'r"
    and institution publiclyPrescribed :: "'r \<Rightarrow> bool"
  assumes "\<not> publiclyPrescribed john"
    "\<forall> r. institution r \<longrightarrow> publiclyPrescribed r"
  shows "\<not> institution john"
  using assms by blast

lemma a_particular_revelation_for_a_short_lived_rite_can_give_a_commission_without_a_public_precept_for_everyone:
  fixes john :: "'r"
    and personallyRevealed commissioned generallyPrescribed :: "'r \<Rightarrow> bool"
  assumes "personallyRevealed john"
    "\<forall> r. personallyRevealed r \<longrightarrow> commissioned r"
    "\<not> generallyPrescribed john"
  shows "commissioned john \<and> \<not> (\<forall> r. commissioned r \<longrightarrow> generallyPrescribed r)"
  using assms by blast

lemma the_sender_in_johns_testimony_gives_both_the_water_commission_and_the_sign_for_recognizing_the_one_who_baptizes_in_the_spirit:
  fixes sender john :: "'p"
    and sendsToWash teachesSign :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "sendsToWash sender john"
    "teachesSign sender john"
  shows "\<exists> p. sendsToWash p john \<and> teachesSign p john"
  using assms by blast

end
