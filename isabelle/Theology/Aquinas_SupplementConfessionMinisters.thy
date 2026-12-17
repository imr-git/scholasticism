theory Aquinas_SupplementConfessionMinisters
  imports Aquinas_SupplementConfessionAsAct
begin

lemma the_silence_of_one_exhortation_would_exclude_a_priestly_condition_only_if_it_stated_every_condition:
  fixes priesthood :: "'e"
    and mentionedInJames requiredInRite :: "'e \<Rightarrow> bool"
  assumes "\<not> mentionedInJames priesthood"
      "(\<forall> x. requiredInRite x \<longrightarrow> mentionedInJames x)"
  shows "\<not> requiredInRite priesthood"
  using assms by blast

lemma the_baptism_analogy_would_transfer_an_unrestricted_ministry_only_if_the_type_of_necessity_were_the_same:
  fixes baptism penance :: "'e"
    and necessary anyHumanMayMinister :: "'e \<Rightarrow> bool"
  assumes "necessary baptism"
      "necessary penance"
      "anyHumanMayMinister baptism"
      "(\<forall> x y. necessary x \<longrightarrow> necessary y \<longrightarrow> anyHumanMayMinister x \<longrightarrow> anyHumanMayMinister y)"
  shows "anyHumanMayMinister penance"
  using assms by blast

lemma greater_prudence_would_suffice_for_ministry_if_assessing_a_penalty_exhausted_its_function:
  fixes layCounselor :: "'e"
    and canAssessBurden canAdminister :: "'e \<Rightarrow> bool"
  assumes "canAssessBurden layCounselor"
      "(\<forall> x. canAssessBurden x \<longrightarrow> canAdminister x)"
  shows "canAdminister layCounselor"
  using assms by blast

lemma the_possibility_of_nonpriestly_governance_would_settle_ministry_only_if_the_two_offices_coincided:
  fixes governor :: "'e"
    and priest overseesFlock mayHearSacramentally :: "'e \<Rightarrow> bool"
  assumes "overseesFlock governor"
      "\<not> priest governor"
      "(\<forall> x. overseesFlock x \<longrightarrow> mayHearSacramentally x)"
  shows "(\<exists> x. mayHearSacramentally x \<and> \<not> priest x)"
  using assms by blast

lemma the_one_who_hears_sacramentally_must_have_the_office_of_absolving_on_the_ordinary_account:
  fixes hearer :: "'e"
    and ordinarySacramentalHearer hasKeys priest :: "'e \<Rightarrow> bool"
  assumes "ordinarySacramentalHearer hearer"
      "(\<forall> x. ordinarySacramentalHearer x \<longrightarrow> hasKeys x)"
      "(\<forall> x. hasKeys x \<longrightarrow> priest x)"
  shows "priest hearer"
  using assms by blast

lemma the_lazarus_figure_requires_a_correspondence_between_the_disciples_and_priestly_ministers:
  fixes minister :: "'e"
    and figuredByDisciples commissionedToLoose priest :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. commissionedToLoose x \<longrightarrow> figuredByDisciples x)"
      "(\<forall> x. figuredByDisciples x \<longrightarrow> priest x)"
      "commissionedToLoose minister"
  shows "priest minister"
  using assms by blast

lemma an_exhortation_can_presuppose_an_earlier_grant_which_determines_its_addressee:
  fixes hearer :: "'e"
    and designatedByPriorInstitution receivesApostolicKeys eligibleUnderJames :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. designatedByPriorInstitution x \<longrightarrow> receivesApostolicKeys x)"
      "(\<forall> x. eligibleUnderJames x \<longrightarrow> designatedByPriorInstitution x)"
      "eligibleUnderJames hearer"
  shows "receivesApostolicKeys hearer"
  using assms by blast

lemma an_adult_can_have_a_relevant_intention_that_an_infant_cannot_form:
  fixes adult infant :: "'e"
    and intendsConfession capableOfReason :: "'e \<Rightarrow> bool"
  assumes "intendsConfession adult"
      "(\<forall> x. intendsConfession x \<longrightarrow> capableOfReason x)"
      "\<not> capableOfReason infant"
  shows "intendsConfession adult \<and> \<not> intendsConfession infant"
  using assms by blast

lemma assessing_magnitude_and_dispensing_sacramental_force_are_distinct_competences:
  fixes layCounselor :: "'e"
    and canAssessMagnitude dispensesSacramentalForce ordained :: "'e \<Rightarrow> bool"
  assumes "canAssessMagnitude layCounselor"
      "\<not> ordained layCounselor"
      "(\<forall> x. dispensesSacramentalForce x \<longrightarrow> ordained x)"
  shows "canAssessMagnitude layCounselor \<and> \<not> dispensesSacramentalForce layCounselor"
  using assms by blast

lemma administrative_knowledge_of_the_flock_can_differ_from_knowledge_required_to_apply_sacramental_medicine:
  fixes governor :: "'e"
    and knowsForOrder administersRemedy priest :: "'e \<Rightarrow> bool"
  assumes "knowsForOrder governor"
      "\<not> priest governor"
      "(\<forall> x. administersRemedy x \<longrightarrow> priest x)"
  shows "knowsForOrder governor \<and> \<not> administersRemedy governor"
  using assms by blast

lemma exclusive_priestly_administration_would_exclude_lay_hearing_if_every_hearing_were_complete_administration:
  fixes layperson :: "'e"
    and priest mayHear dispensesCompleteRite :: "'e \<Rightarrow> bool"
  assumes "\<not> priest layperson"
      "(\<forall> x. dispensesCompleteRite x \<longrightarrow> priest x)"
      "(\<forall> x. mayHear x \<longrightarrow> dispensesCompleteRite x)"
  shows "\<not> mayHear layperson"
  using assms by blast

lemma an_unqualified_judicial_rule_would_exclude_any_hearing_by_one_lacking_strict_jurisdiction:
  fixes hearer :: "'e"
    and hasStrictJudgment mayReceiveSubmission :: "'e \<Rightarrow> bool"
  assumes "\<not> hasStrictJudgment hearer"
      "(\<forall> x. mayReceiveSubmission x \<longrightarrow> hasStrictJudgment x)"
  shows "\<not> mayReceiveSubmission hearer"
  using assms by blast

lemma the_repetition_objection_requires_a_previous_licit_hearing_always_to_have_completed_the_sacrament:
  fixes emergencyAct :: "'e"
    and licitInNecessity mustLaterConfess :: "'e \<Rightarrow> bool"
  assumes "mustLaterConfess emergencyAct"
      "(\<forall> x. licitInNecessity x \<longrightarrow> \<not> mustLaterConfess x)"
  shows "\<not> licitInNecessity emergencyAct"
  using assms by blast

lemma lombards_stated_exception_covers_the_case_of_an_available_companion_and_an_unavailable_priest:
  fixes encounter :: "'e"
    and lacksPriest hasCompanion mayDisclose :: "'e \<Rightarrow> bool"
  assumes "lacksPriest encounter"
      "hasCompanion encounter"
      "(\<forall> x. lacksPriest x \<longrightarrow> hasCompanion x \<longrightarrow> mayDisclose x)"
  shows "mayDisclose encounter"
  using assms by blast

lemma the_penitents_constitutive_acts_can_be_present_while_the_ministers_completing_act_is_missing:
  fixes emergency :: "'e"
    and penitentHasDisclosed priestlyAbsolution completeSacrament :: "'e \<Rightarrow> bool"
  assumes "penitentHasDisclosed emergency"
      "\<not> priestlyAbsolution emergency"
      "(\<forall> x. completeSacrament x \<longrightarrow> priestlyAbsolution x)"
  shows "penitentHasDisclosed emergency \<and> \<not> completeSacrament emergency"
  using assms by blast

lemma submission_in_view_of_a_priest_can_stand_alongside_the_absence_of_absolute_jurisdiction:
  fixes hearer :: "'e"
    and submittedToInNecessity hasAbsoluteJurisdiction :: "'e \<Rightarrow> bool"
  assumes "submittedToInNecessity hearer"
      "\<not> hasAbsoluteJurisdiction hearer"
  shows "\<not> ((\<forall> x. submittedToInNecessity x \<longrightarrow> hasAbsoluteJurisdiction x))"
  using assms by blast

lemma pardon_before_god_can_precede_ecclesial_reconciliation_when_priestly_absolution_is_still_due:
  fixes person :: "'e"
    and pardonedBeforeGod receivedAbsolution reconciledToChurch :: "'e \<Rightarrow> bool"
  assumes "pardonedBeforeGod person"
      "\<not> receivedAbsolution person"
      "(\<forall> x. reconciledToChurch x \<longrightarrow> receivedAbsolution x)"
  shows "pardonedBeforeGod person \<and> \<not> reconciledToChurch person"
  using assms by blast

lemma the_objection_against_lay_hearing_assumes_only_a_strict_sacrament_can_address_a_venial_fault:
  fixes disclosure :: "'e"
    and neededForSalvation entrustedToLay :: "'e \<Rightarrow> bool"
  assumes "\<not> neededForSalvation disclosure"
      "(\<forall> x. entrustedToLay x \<longrightarrow> neededForSalvation x)"
  shows "\<not> entrustedToLay disclosure"
  using assms by blast

lemma parallel_orientation_to_venial_faults_would_transfer_the_ministerial_restriction_only_under_a_further_rule:
  fixes anointing disclosure :: "'e"
    and addressesVenials layMayPerform :: "'e \<Rightarrow> bool"
  assumes "addressesVenials anointing"
      "addressesVenials disclosure"
      "\<not> layMayPerform anointing"
      "(\<forall> x y. addressesVenials x \<longrightarrow> addressesVenials y \<longrightarrow> \<not> layMayPerform x \<longrightarrow> \<not> layMayPerform y)"
  shows "\<not> layMayPerform disclosure"
  using assms by blast

lemma bedes_distinction_assigns_ordinary_lighter_faults_to_a_disclosure_before_peers:
  fixes fault :: "'e"
    and dailyLight mayDiscloseToPeer :: "'e \<Rightarrow> bool"
  assumes "dailyLight fault"
      "(\<forall> x. dailyLight x \<longrightarrow> mayDiscloseToPeer x)"
  shows "mayDiscloseToPeer fault"
  using assms by blast

lemma a_sacramental_aid_can_operate_without_full_reception_of_a_sacrament_in_the_venial_case:
  fixes rite :: "'e"
    and isSacramentalAid conveysFullSacrament canAssistRemission :: "'e \<Rightarrow> bool"
  assumes "isSacramentalAid rite"
      "\<not> conveysFullSacrament rite"
      "(\<forall> x. isSacramentalAid x \<longrightarrow> canAssistRemission x)"
  shows "canAssistRemission rite \<and> \<not> conveysFullSacrament rite"
  using assms by blast

lemma a_consequence_for_venial_sin_is_distinct_from_a_sacraments_direct_object:
  fixes anointing :: "'e"
    and alsoRemediesVenial directlyInstitutedForVenial :: "'e \<Rightarrow> bool"
  assumes "alsoRemediesVenial anointing"
      "\<not> directlyInstitutedForVenial anointing"
  shows "\<not> ((\<forall> x. alsoRemediesVenial x \<longrightarrow> directlyInstitutedForVenial x))"
  using assms by blast

end
