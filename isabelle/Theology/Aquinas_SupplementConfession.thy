theory Aquinas_SupplementConfession
  imports Aquinas_SupplementContrition
begin

lemma a_ministers_suited_remedy_presupposes_disclosure_of_a_hidden_fault:
  fixes fault :: "'e"
    and suitedRemedy knownToMinister hiddenDisclosed :: "'e \<Rightarrow> bool"
  assumes "suitedRemedy fault"
      "(\<forall> x. suitedRemedy x \<longrightarrow> knownToMinister x)"
      "(\<forall> x. knownToMinister x \<longrightarrow> hiddenDisclosed x)"
  shows "hiddenDisclosed fault"
  using assms by blast

lemma sacramental_necessity_derives_from_divine_institution:
  fixes confession :: "'e"
    and sacramentallyRequired divinelyInstituted arisesFromNature :: "'e \<Rightarrow> bool"
  assumes "sacramentallyRequired confession"
      "(\<forall> x. sacramentallyRequired x \<longrightarrow> divinelyInstituted x)"
      "(\<forall> x. divinelyInstituted x \<longrightarrow> \<not> arisesFromNature x)"
  shows "divinelyInstituted confession \<and> \<not> arisesFromNature confession"
  using assms by blast

lemma the_historical_general_precept_and_the_need_for_a_remedy_have_different_scope:
  fixes baptized :: "'e"
    and underGeneralStatute postBaptismalMortal requiresRemedy :: "'e \<Rightarrow> bool"
  assumes "underGeneralStatute baptized"
      "\<not> postBaptismalMortal baptized"
      "(\<forall> x. requiresRemedy x \<longrightarrow> postBaptismalMortal x)"
  shows "underGeneralStatute baptized \<and> \<not> requiresRemedy baptized"
  using assms by blast

lemma a_statement_at_variance_with_conscience_fails_as_self_disclosure:
  fixes statement :: "'e"
    and professed heldInConscience :: "'e \<Rightarrow> 'f"
    and authentic :: "'e \<Rightarrow> bool"
  assumes "professed statement \<noteq> heldInConscience statement"
      "(\<forall> s. authentic s \<longrightarrow> professed s = heldInConscience s)"
  shows "\<not> authentic statement"
  using assms by blast

lemma a_standing_purpose_and_its_immediately_due_execution_can_diverge:
  fixes occasion :: "'e"
    and purposeRequired dueNow urgency :: "'e \<Rightarrow> bool"
  assumes "purposeRequired occasion"
      "\<not> urgency occasion"
      "(\<forall> t. dueNow t \<longrightarrow> urgency t)"
  shows "purposeRequired occasion \<and> \<not> dueNow occasion"
  using assms by blast

lemma dispensing_from_a_schedule_does_not_confer_power_to_abolish_a_sacrament:
  fixes pope christ :: "'e"
    and canRelaxSchedule altersInstitution possessesExcellence :: "'e \<Rightarrow> bool"
  assumes "canRelaxSchedule pope"
      "(\<forall> x. altersInstitution x \<longrightarrow> possessesExcellence x)"
      "(\<forall> x. possessesExcellence x \<longrightarrow> x = christ)"
      "pope \<noteq> christ"
  shows "canRelaxSchedule pope \<and> \<not> altersInstitution pope"
  using assms by blast

lemma a_definition_can_mark_the_kind_object_and_motive_of_confession:
  fixes act :: "'e"
    and discloses hiddenSin hopedPardon actKind objectIdentified motiveIdentified :: "'e \<Rightarrow> bool"
  assumes "discloses act"
      "hiddenSin act"
      "hopedPardon act"
      "(\<forall> x. discloses x \<longrightarrow> actKind x)"
      "(\<forall> x. hiddenSin x \<longrightarrow> objectIdentified x)"
      "(\<forall> x. hopedPardon x \<longrightarrow> motiveIdentified x)"
  shows "actKind act \<and> objectIdentified act \<and> motiveIdentified act"
  using assms by blast

lemma truthful_disclosure_can_be_good_in_kind_without_all_due_circumstances:
  fixes act :: "'e"
    and disclosesTruth goodInKind circumstancesDue fullyVirtuous :: "'e \<Rightarrow> bool"
  assumes "disclosesTruth act"
      "(\<forall> x. disclosesTruth x \<longrightarrow> goodInKind x)"
      "\<not> circumstancesDue act"
      "(\<forall> x. fullyVirtuous x \<longrightarrow> circumstancesDue x)"
  shows "goodInKind act \<and> \<not> fullyVirtuous act"
  using assms by blast

lemma the_special_object_specifies_confession_as_an_act_of_penance:
  fixes confession :: "'e"
    and truthful directedToRemission :: "'e \<Rightarrow> bool"
    and specialDifficulty belongsToPenance :: "'e \<Rightarrow> bool"
  assumes "truthful confession"
      "directedToRemission confession"
      "(\<forall> x. truthful x \<longrightarrow> directedToRemission x \<longrightarrow> specialDifficulty x)"
      "(\<forall> x. directedToRemission x \<longrightarrow> specialDifficulty x \<longrightarrow> belongsToPenance x)"
  shows "belongsToPenance confession"
  using assms by blast

lemma the_ordinary_sacramental_minister_has_priestly_office:
  fixes minister :: "'e"
    and dispensesPenance ministersToBody priest :: "'e \<Rightarrow> bool"
  assumes "dispensesPenance minister"
      "(\<forall> x. dispensesPenance x \<longrightarrow> ministersToBody x)"
      "(\<forall> x. ministersToBody x \<longrightarrow> priest x)"
  shows "priest minister"
  using assms by blast

lemma a_lay_recipient_in_necessity_and_the_ordinary_office_are_distinct:
  fixes layPerson :: "'e"
    and necessityRecipient hears ordinaryOffice priest :: "'e \<Rightarrow> bool"
  assumes "necessityRecipient layPerson"
      "(\<forall> x. necessityRecipient x \<longrightarrow> hears x)"
      "\<not> priest layPerson"
      "(\<forall> x. ordinaryOffice x \<longrightarrow> priest x)"
  shows "hears layPerson \<and> \<not> ordinaryOffice layPerson"
  using assms by blast

lemma venial_fault_does_not_itself_create_a_need_for_ecclesial_reconciliation:
  fixes fault :: "'e"
    and venial separates requiresReconciliation :: "'e \<Rightarrow> bool"
  assumes "venial fault"
      "(\<forall> f. venial f \<longrightarrow> \<not> separates f)"
      "(\<forall> f. requiresReconciliation f \<longrightarrow> separates f)"
  shows "\<not> requiresReconciliation fault"
  using assms by blast

lemma authority_to_absolve_presupposes_jurisdiction_to_bind:
  fixes priest :: "'e"
    and canAbsolve canBind hasJurisdiction :: "'e \<Rightarrow> bool"
  assumes "canAbsolve priest"
      "(\<forall> x. canAbsolve x \<longrightarrow> canBind x)"
      "(\<forall> x. canBind x \<longrightarrow> hasJurisdiction x)"
  shows "hasJurisdiction priest"
  using assms by blast

lemma delegated_jurisdiction_can_remedy_a_lack_of_local_authority:
  fixes delegate superior :: "'e"
    and hasImmediateJurisdiction canCommission :: "'e \<Rightarrow> bool"
    and appointed authorizedBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "hasImmediateJurisdiction superior"
      "appointed superior delegate"
      "(\<forall> x. hasImmediateJurisdiction x \<longrightarrow> canCommission x)"
      "(\<forall> x y. canCommission x \<longrightarrow> appointed x y \<longrightarrow> authorizedBy y x)"
  shows "authorizedBy delegate superior"
  using assms by blast

lemma necessity_can_activate_a_priests_power_despite_local_restriction:
  fixes minister :: "'e"
    and holdsKeys normalLocalJurisdiction emergency permittedInEmergency :: "'e \<Rightarrow> bool"
  assumes "holdsKeys minister"
      "\<not> normalLocalJurisdiction minister"
      "emergency minister"
      "(\<forall> x. holdsKeys x \<longrightarrow> emergency x \<longrightarrow> permittedInEmergency x)"
  shows "permittedInEmergency minister \<and> \<not> normalLocalJurisdiction minister"
  using assms by blast

lemma medicinal_satisfaction_has_a_measure_beyond_comparative_debt:
  fixes first second :: "'e"
    and severity remedyNeed :: "'e \<Rightarrow> 'f"
    and ordered :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "ordered (severity first) (severity second)"
      "\<not> ordered (remedyNeed first) (remedyNeed second)"
  shows "\<not> ((\<forall> x y. ordered (severity x) (severity y) \<longrightarrow> ordered (remedyNeed x) (remedyNeed y)))"
  using assms by blast

lemma confession_can_be_validly_made_while_its_fruit_is_obstructed:
  fixes act :: "'e"
    and truthfullyDiscloses submittedToKeys confesses obstacle obtainsFruit :: "'e \<Rightarrow> bool"
  assumes "truthfullyDiscloses act"
      "submittedToKeys act"
      "(\<forall> x. truthfullyDiscloses x \<longrightarrow> submittedToKeys x \<longrightarrow> confesses x)"
      "obstacle act"
      "(\<forall> x. obstacle x \<longrightarrow> \<not> obtainsFruit x)"
  shows "confesses act \<and> \<not> obtainsFruit act"
  using assms by blast

lemma a_hidden_remembered_fault_breaks_the_integrity_of_confession:
  fixes fault :: "'e"
    and remembered disclosed :: "'e \<Rightarrow> bool"
    and completeAccount :: "bool"
  assumes "remembered fault"
      "\<not> disclosed fault"
      "completeAccount \<longrightarrow> (\<forall> x. remembered x \<longrightarrow> disclosed x)"
  shows "\<not> completeAccount"
  using assms by blast

lemma ordinary_speech_is_the_determined_mode_of_sacramental_manifestation:
  fixes speech sign :: "'e"
    and customary alternative :: "'e \<Rightarrow> bool"
    and primaryMode :: "'e \<Rightarrow> bool"
  assumes "customary speech"
      "alternative sign"
      "(\<forall> x. customary x \<longrightarrow> primaryMode x)"
      "(\<forall> x. alternative x \<longrightarrow> \<not> primaryMode x)"
  shows "primaryMode speech \<and> \<not> primaryMode sign"
  using assms by blast

lemma integrity_and_frequency_have_different_status_as_conditions:
  fixes complete frequent :: "'e"
    and essential conducive :: "'e \<Rightarrow> bool"
    and requiredForValidity :: "'e \<Rightarrow> bool"
  assumes "essential complete"
      "conducive frequent"
      "\<not> essential frequent"
      "(\<forall> x. requiredForValidity x \<longleftrightarrow> essential x)"
  shows "requiredForValidity complete \<and> conducive frequent \<and> \<not> requiredForValidity frequent"
  using assms by blast

lemma later_confession_can_increase_grace_after_prior_remission:
  fixes penitent :: "'e"
    and earlierRemission actualConfession noObstacle growthInGrace :: "'e \<Rightarrow> bool"
  assumes "earlierRemission penitent"
      "actualConfession penitent"
      "noObstacle penitent"
      "(\<forall> x. actualConfession x \<longrightarrow> noObstacle x \<longrightarrow> growthInGrace x)"
  shows "earlierRemission penitent \<and> growthInGrace penitent"
  using assms by blast

lemma release_from_eternal_penalty_can_coexist_with_a_measurable_temporal_debt:
  fixes penitent :: "'e"
    and absolved eternalDebt residualDebt madeProportionate :: "'e \<Rightarrow> bool"
  assumes "absolved penitent"
      "(\<forall> x. absolved x \<longrightarrow> \<not> eternalDebt x)"
      "residualDebt penitent"
      "(\<forall> x. absolved x \<longrightarrow> residualDebt x \<longrightarrow> madeProportionate x)"
  shows "\<not> eternalDebt penitent \<and> madeProportionate penitent"
  using assms by blast

lemma removing_the_two_named_obstacles_opens_the_way_to_paradise:
  fixes person :: "'e"
    and blocked guilt outstandingPenalty :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. blocked x \<longrightarrow> guilt x \<or> outstandingPenalty x)"
      "\<not> guilt person"
      "\<not> outstandingPenalty person"
  shows "\<not> blocked person"
  using assms by blast

lemma submission_to_the_keys_locates_hope_in_christs_passion:
  fixes penitent :: "'e"
    and submitsToKeys reachesChristsRemedy hasGroundForHope :: "'e \<Rightarrow> bool"
  assumes "submitsToKeys penitent"
      "(\<forall> x. submitsToKeys x \<longrightarrow> reachesChristsRemedy x)"
      "(\<forall> x. reachesChristsRemedy x \<longrightarrow> hasGroundForHope x)"
  shows "hasGroundForHope penitent"
  using assms by blast

lemma forgetfulness_preserves_general_submission_but_omits_particular_shame:
  fixes forgotten :: "'e"
    and submittedGenerally remembered specificallyConfessed undergoesShame :: "'e \<Rightarrow> bool"
  assumes "submittedGenerally forgotten"
      "\<not> remembered forgotten"
      "(\<forall> x. specificallyConfessed x \<longrightarrow> remembered x)"
      "(\<forall> x. undergoesShame x \<longrightarrow> specificallyConfessed x)"
  shows "submittedGenerally forgotten \<and> \<not> undergoesShame forgotten"
  using assms by blast

end
