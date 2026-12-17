theory Ordinary_Office_And_Baptism_In_Necessity
  imports Lombard_Baptismal_Ministry_And_Confirmation_Arguments Solemnity_And_The_Causes_Of_The_Baptismal_Effect
begin

lemma the_joint_commission_to_teach_and_baptize_entails_a_diaconal_baptismal_office_only_if_the_two_duties_have_identical_extension:
  fixes deacon :: "'p"
    and evangelizes baptizesByOffice :: "'p \<Rightarrow> bool"
  assumes "evangelizes deacon"
    "\<forall> p. evangelizes p \<longrightarrow> baptizesByOffice p"
  shows "baptizesByOffice deacon"
  using assms by blast

lemma reading_or_catechizing_can_be_a_ministry_of_the_gospel_without_including_the_bishops_office_of_perfecting_by_instruction:
  fixes deacon :: "'p"
    and catechizes perfectsByTeaching :: "'p \<Rightarrow> bool"
  assumes "catechizes deacon \<and> \<not> perfectsByTeaching deacon"
  shows "\<not> (\<forall> p. catechizes p \<longrightarrow> perfectsByTeaching p)"
  using assms by blast

lemma sharing_a_purifying_effect_with_the_deacons_office_would_assign_baptism_to_it_only_if_purification_exhausted_the_rite:
  fixes baptism :: "'r"
    and purifies inOffice :: "'r \<Rightarrow> bool"
  assumes "purifies baptism"
    "\<forall> r. purifies r \<longrightarrow> inOffice r"
  shows "inOffice baptism"
  using assms by blast

lemma the_illuminating_effect_of_baptism_exceeds_an_office_restricted_to_purifying_and_preparing:
  fixes baptism :: "'r"
    and purifies illuminates withinRestrictedOffice :: "'r \<Rightarrow> bool"
  assumes "purifies baptism \<and> illuminates baptism"
    "\<forall> r. withinRestrictedOffice r \<longrightarrow> \<not> illuminates r"
  shows "purifies baptism \<and> \<not> withinRestrictedOffice baptism"
  using assms by blast

lemma the_case_of_lawrence_establishes_an_occurrence_without_by_itself_establishing_an_ordinary_office:
  fixes lawrence :: "'p"
    and hasBaptized hasOrdinaryOffice :: "'p \<Rightarrow> bool"
  assumes "hasBaptized lawrence"
    "\<forall> p. hasBaptized p \<longrightarrow> hasOrdinaryOffice p"
  shows "hasOrdinaryOffice lawrence"
  using assms by blast

lemma an_emergency_permission_accounts_for_lawrences_ministry_while_the_rule_for_ordinary_cases_can_remain_in_force:
  fixes urgent routine :: "'c"
    and higherAbsent danger permitted :: "'c \<Rightarrow> bool"
  assumes "higherAbsent urgent \<and> danger urgent"
    "\<forall> c. higherAbsent c \<longrightarrow> danger c \<longrightarrow> permitted c"
    "\<not> danger routine"
    "\<forall> c. permitted c \<longrightarrow> danger c"
  shows "permitted urgent \<and> \<not> permitted routine"
  using assms by blast

lemma gelasiuss_rule_requires_either_the_higher_ministers_presence_or_the_stated_extreme_necessity_for_the_deacons_permission:
  fixes routine :: "'c"
    and higherPresent extreme permitted :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. permitted c \<longrightarrow> higherPresent c \<or> extreme c"
    "\<not> higherPresent routine \<and> \<not> extreme routine"
  shows "\<not> permitted routine"
  using assms by blast

lemma giving_two_tasks_to_the_apostles_would_reserve_both_to_bishops_if_the_mode_of_exercising_them_were_identical:
  fixes teaching baptism :: "'o"
    and givenToApostles personallyReserved :: "'o \<Rightarrow> bool"
  assumes "givenToApostles teaching \<and> givenToApostles baptism"
    "\<forall> task. givenToApostles task \<longrightarrow> personallyReserved task"
  shows "personallyReserved baptism"
  using assms by blast

lemma pauls_primary_mission_to_preach_is_compatible_with_his_having_baptized_some_people:
  fixes paul :: "'p"
    and chieflySentToBaptize hasBaptized :: "'p \<Rightarrow> bool"
  assumes "\<not> chieflySentToBaptize paul"
    "hasBaptized paul"
  shows "\<not> (\<forall> p. hasBaptized p \<longrightarrow> chieflySentToBaptize p)"
  using assms by blast

lemma episcopal_governance_would_reserve_admission_to_the_church_if_every_act_of_admission_required_the_highest_governor:
  fixes priest :: "'p"
    and admitsMembers highestGovernor :: "'p \<Rightarrow> bool"
  assumes "\<not> highestGovernor priest"
    "\<forall> p. admitsMembers p \<longrightarrow> highestGovernor p"
  shows "\<not> admitsMembers priest"
  using assms by blast

lemma the_division_of_greater_and_lesser_matters_in_exodus_permits_admission_at_entry_level_to_belong_to_a_lower_office:
  fixes baptism :: "'r"
    and entryMatter withinLesserOffice :: "'r \<Rightarrow> bool"
  assumes "entryMatter baptism"
    "\<forall> r. entryMatter r \<longrightarrow> withinLesserOffice r"
  shows "withinLesserOffice baptism"
  using assms by blast

lemma reservation_of_lesser_acts_to_the_bishop_would_reserve_baptism_if_offices_were_allocated_by_one_scale_of_greatness:
  fixes baptism altar :: "'r"
    and greater :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and reserved :: "'r \<Rightarrow> bool"
  assumes "reserved altar"
    "greater baptism altar"
    "\<forall> x y. greater x y \<longrightarrow> reserved y \<longrightarrow> reserved x"
  shows "reserved baptism"
  using assms by blast

lemma the_priority_of_baptism_for_reception_can_coexist_with_a_later_rite_ranked_higher_as_an_end:
  fixes baptism eucharist :: "'r"
    and orderedTo precedes :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "orderedTo baptism eucharist"
    "precedes baptism eucharist"
    "\<forall> x y. precedes x y \<longrightarrow> \<not> precedes y x"
  shows "orderedTo baptism eucharist \<and> \<not> precedes eucharist baptism"
  by (rule the_highest_sacrament_as_end_need_not_be_the_first_in_reception[where baptism=baptism and eucharist=eucharist and orderedTo=orderedTo and receivedBefore=precedes, OF assms(1-3)])

lemma the_priest_who_ministers_the_eucharistic_whole_can_have_ordinary_charge_of_the_rite_admitting_its_members:
  fixes priest :: "'p"
    and ministersEucharist receivesMembers ordinaryBaptizer :: "'p \<Rightarrow> bool"
  assumes "ministersEucharist priest"
    "\<forall> p. ministersEucharist p \<longrightarrow> receivesMembers p"
    "\<forall> p. receivesMembers p \<longrightarrow> ordinaryBaptizer p"
  shows "ordinaryBaptizer priest"
  by (rule responsibility_for_the_sacramental_whole_includes_disposition_of_its_members[where priest=priest and ministersEucharist=ministersEucharist and receivesMembers=receivesMembers and ordinaryBaptizer=ordinaryBaptizer, OF assms(1-3)])

lemma assignment_to_the_priestly_office_would_exclude_every_lay_minister_only_if_ordinary_office_were_an_absolute_requirement:
  fixes lay :: "'p"
    and ordained canConfer :: "'p \<Rightarrow> bool"
  assumes "\<not> ordained lay"
    "\<forall> p. canConfer p \<longrightarrow> ordained p"
  shows "\<not> canConfer lay"
  using assms by blast

lemma a_baptism_conferred_outside_the_ministers_ordinary_permission_can_remain_valid_and_exclude_repetition:
  fixes actGiven :: "'r"
    and permitted valid mayRepeat :: "'r \<Rightarrow> bool"
  assumes "\<not> permitted actGiven"
    "valid actGiven"
    "\<forall> r. valid r \<longrightarrow> \<not> mayRepeat r"
  shows "(\<not> permitted actGiven \<and> \<not> mayRepeat actGiven) \<and> \<not> (\<forall> r. valid r \<longrightarrow> permitted r)"
  using assms by blast

lemma restriction_of_lesser_preparatory_observances_does_not_settle_the_minister_of_the_greater_rite_without_a_rule_of_monotonicity:
  fixes baptism blessing :: "'r"
    and greater :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
    and restricted :: "'r \<Rightarrow> bool"
  assumes "restricted blessing"
    "greater baptism blessing"
    "\<forall> x y. greater x y \<longrightarrow> restricted y \<longrightarrow> restricted x"
  shows "restricted baptism"
  using assms by blast

lemma the_restriction_on_solemn_observances_does_not_make_those_observances_conditions_for_an_emergency_baptism:
  fixes urgent :: "'r"
    and baptismValid prepared :: "'r \<Rightarrow> bool"
  assumes "baptismValid urgent"
    "\<not> prepared urgent"
  shows "\<not> (\<forall> r. baptismValid r \<longrightarrow> prepared r)"
  by (rule a_preparatory_rite_can_have_a_purpose_without_being_necessary_for_valid_baptism[where exception=urgent and baptismValid=baptismValid and prepared=prepared, OF assms(1,2)])

lemma a_shared_description_as_necessary_would_transfer_the_rule_about_absolution_only_if_it_determined_the_same_ministerial_conditions:
  fixes penance baptism :: "'r"
    and necessary priestRequired :: "'r \<Rightarrow> bool"
  assumes "necessary penance \<and> necessary baptism"
    "priestRequired penance"
    "\<forall> x y. necessary x \<longrightarrow> necessary y \<longrightarrow> priestRequired x \<longrightarrow> priestRequired y"
  shows "priestRequired baptism"
  using assms by blast

lemma the_possibility_of_contrition_in_the_absence_of_priestly_absolution_undermines_the_claim_of_identical_necessity:
  fixes penitent :: "'p"
    and contrite priestlyAbsolution hasRemedy :: "'p \<Rightarrow> bool"
  assumes "contrite penitent \<and> \<not> priestlyAbsolution penitent"
    "\<forall> p. contrite p \<longrightarrow> hasRemedy p"
  shows "hasRemedy penitent \<and> \<not> (\<forall> p. hasRemedy p \<longrightarrow> priestlyAbsolution p)"
  using assms by blast

lemma the_permission_in_urgent_necessity_rules_out_the_claim_that_every_capable_minister_must_have_received_orders:
  fixes layperson :: "'p"
    and ordained canBaptizeInNeed :: "'p \<Rightarrow> bool"
  assumes "\<not> ordained layperson"
    "canBaptizeInNeed layperson"
  shows "\<not> (\<forall> p. canBaptizeInNeed p \<longrightarrow> ordained p)"
  by (rule universal_availability_in_need_rules_out_an_absolute_ordained_minister_requirement[where layperson=layperson and ordained=ordained and canBaptizeInNeed=canBaptizeInNeed, OF assms(1,2)])

lemma the_conciliar_restriction_on_presumption_would_exclude_emergency_baptism_only_under_an_unqualified_reading:
  fixes urgent :: "'c"
    and publicOrdinary forbidden :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. publicOrdinary c \<longrightarrow> forbidden c"
    "publicOrdinary urgent"
  shows "forbidden urgent"
  using assms by blast

lemma the_rule_about_the_ordinary_public_ministry_can_coexist_with_the_permission_in_necessity_even_for_one_without_that_office:
  fixes urgent routine :: "'c"
    and priestsAbsent danger permission permittedWoman holy :: "'c \<Rightarrow> bool"
  assumes "priestsAbsent urgent \<and> danger urgent"
    "\<forall> x. priestsAbsent x \<longrightarrow> danger x \<longrightarrow> permission x"
    "\<not> danger routine"
    "\<forall> x. permission x \<longrightarrow> danger x"
    "\<forall> x. permittedWoman x \<longrightarrow> danger x"
    "holy routine"
  shows "(permission urgent \<and> \<not> permission routine) \<and> (holy routine \<and> \<not> permittedWoman routine) \<and> \<not> (\<forall> x. holy x \<longrightarrow> permittedWoman x)"
  by (rule the_permission_to_baptize_when_the_priests_are_absent_and_danger_is_imminent_does_not_establish_an_ordinary_office[where urgent=urgent and routine=routine and priestsAbsent=priestsAbsent and danger=danger and permission=permission and permittedWoman=permittedWoman and holy=holy, OF assms(1-6)])

lemma a_requirement_for_prelacy_would_apply_to_every_minister_only_if_every_baptism_exercised_that_office:
  fixes woman :: "'p"
    and prelate emergencyMinister :: "'p \<Rightarrow> bool"
  assumes "\<not> prelate woman"
    "\<forall> p. emergencyMinister p \<longrightarrow> prelate p"
  shows "\<not> emergencyMinister woman"
  using assms by blast

lemma the_requirement_for_the_shepherd_or_delegate_in_solemn_administration_need_not_extend_to_emergencies:
  fixes caseGiven :: "'r"
    and emergency valid fromPastor :: "'r \<Rightarrow> bool"
  assumes "emergency caseGiven \<and> \<not> fromPastor caseGiven"
    "\<forall> r. emergency r \<longrightarrow> valid r"
  shows "\<not> (\<forall> r. valid r \<longrightarrow> fromPastor r)"
  using assms by blast

lemma the_analogy_with_paternity_imposes_a_restriction_only_if_natural_and_instrumental_generation_have_identical_requirements:
  fixes woman :: "'p"
    and naturalFather canMinister :: "'p \<Rightarrow> bool"
  assumes "\<not> naturalFather woman"
    "\<forall> p. canMinister p \<longrightarrow> naturalFather p"
  shows "\<not> canMinister woman"
  using assms by blast

lemma christs_instrumental_agency_is_shared_by_the_ministers_regardless_of_the_natural_roles_invoked_in_the_objection:
  fixes woman man :: "'p"
    and servesAsInstrument canMinister :: "'p \<Rightarrow> bool"
  assumes "servesAsInstrument woman \<and> servesAsInstrument man"
    "\<forall> p. servesAsInstrument p \<longrightarrow> canMinister p"
  shows "canMinister woman \<and> canMinister man"
  using assms by blast

lemma urbans_ruling_supplies_a_counterexample_to_unconditional_invalidity_based_on_the_ministers_sex:
  fixes instanceGiven :: "'r"
    and womanMinisters trinitarian urgent valid :: "'r \<Rightarrow> bool"
  assumes "womanMinisters instanceGiven \<and> trinitarian instanceGiven \<and> urgent instanceGiven"
    "\<forall> r. womanMinisters r \<longrightarrow> trinitarian r \<longrightarrow> urgent r \<longrightarrow> valid r"
  shows "\<not> (\<forall> r. womanMinisters r \<longrightarrow> \<not> valid r)"
  using assms by blast

end
