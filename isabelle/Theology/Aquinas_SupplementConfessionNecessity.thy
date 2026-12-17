theory Aquinas_SupplementConfessionNecessity
  imports Aquinas_SupplementContritionEfficacy
begin

lemma grace_as_sufficient_cause_would_exclude_confession_only_if_grace_were_available_independently_of_it:
  fixes forgiven :: "'e"
    and receivesGrace receivesOrDesiresConfession :: "'e \<Rightarrow> bool"
  assumes "receivesGrace forgiven"
      "\<not> receivesOrDesiresConfession forgiven"
  shows "\<not> ((\<forall> x. receivesGrace x \<longrightarrow> receivesOrDesiresConfession x))"
  using assms by blast

lemma an_argument_from_silence_requires_completeness_of_the_record:
  fixes peter :: "'e"
    and confessionRecorded confessed :: "'e \<Rightarrow> bool"
  assumes "\<not> confessionRecorded peter"
      "(\<forall> x. confessed x \<longrightarrow> confessionRecorded x)"
  shows "\<not> confessed peter"
  using assms by blast

lemma an_external_remedy_for_inherited_fault_does_not_formally_imply_an_exclusively_internal_remedy_for_personal_fault:
  fixes actual :: "'e"
    and personallyCaused needsCooperation needsExternalHelp :: "'e \<Rightarrow> bool"
  assumes "personallyCaused actual"
      "(\<forall> x. personallyCaused x \<longrightarrow> needsCooperation x)"
      "(\<forall> x. needsCooperation x \<longrightarrow> \<not> needsExternalHelp x)"
  shows "\<not> needsExternalHelp actual"
  using assms by blast

lemma a_self_imposed_penalty_can_match_the_magnitude_of_a_judicial_penalty_without_its_institutional_source:
  fixes ownPenalty imposedPenalty :: "nat"
  assumes "imposedPenalty \<le> ownPenalty"
  shows "\<not> ownPenalty < imposedPenalty"
  using assms by auto

lemma the_need_for_a_remedy_through_another_can_imply_the_need_to_disclose_the_illness:
  fixes person :: "'e"
    and needsRemedy reliesOnPhysician mustDisclose :: "'e \<Rightarrow> bool"
  assumes "needsRemedy person"
      "(\<forall> x. needsRemedy x \<longrightarrow> reliesOnPhysician x)"
      "(\<forall> x. reliesOnPhysician x \<longrightarrow> mustDisclose x)"
  shows "mustDisclose person"
  using assms by blast

lemma separating_judge_and_defendant_creates_a_need_for_the_other_judges_knowledge:
  fixes accused judge :: "'e"
    and judges obtainsDisclosure :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "judges judge accused"
      "judge \<noteq> accused"
      "(\<forall> x y. judges x y \<longrightarrow> x \<noteq> y \<longrightarrow> obtainsDisclosure x y)"
  shows "(\<exists> x. x \<noteq> accused \<and> obtainsDisclosure x accused)"
  using assms by blast

lemma graces_sufficiency_for_pardon_is_compatible_with_an_actual_or_intended_sacramental_condition:
  fixes penitent :: "'e"
    and hasGrace forgiven actualConfession intendsConfession :: "'e \<Rightarrow> bool"
  assumes "hasGrace penitent"
      "(\<forall> x. hasGrace x \<longrightarrow> forgiven x)"
      "(\<forall> x. hasGrace x \<longrightarrow> actualConfession x \<or> intendsConfession x)"
  shows "forgiven penitent \<and> (actualConfession penitent \<or> intendsConfession penitent)"
  using assms by blast

lemma a_missing_report_is_compatible_with_an_occurrence_and_christs_extraordinary_power_supplies_a_second_answer:
  fixes caseA caseB :: "'e"
    and recorded occurred receivedDirectly :: "'e \<Rightarrow> bool"
  assumes "\<not> recorded caseA"
      "occurred caseA"
      "receivedDirectly caseB"
  shows "((\<exists> x. occurred x \<and> \<not> recorded x)) \<and> ((\<exists> y. receivedDirectly y))"
  using assms by blast

lemma personal_cooperation_with_a_remedy_does_not_imply_independent_sufficiency:
  fixes actual :: "'e"
    and needsOwnCooperation beyondUnaidedPower externallyAssisted :: "'e \<Rightarrow> bool"
  assumes "needsOwnCooperation actual"
      "beyondUnaidedPower actual"
      "(\<forall> x. beyondUnaidedPower x \<longrightarrow> externallyAssisted x)"
  shows "needsOwnCooperation actual \<and> externallyAssisted actual"
  using assms by blast

lemma sacramental_satisfaction_requires_more_than_the_numerical_measure_of_a_chosen_penalty:
  fixes selfChosen :: "'e"
    and sufficientInMagnitude imposedThroughKeys sacramentalSatisfaction :: "'e \<Rightarrow> bool"
  assumes "sufficientInMagnitude selfChosen"
      "\<not> imposedThroughKeys selfChosen"
      "(\<forall> x. sacramentalSatisfaction x \<longrightarrow> imposedThroughKeys x)"
  shows "sufficientInMagnitude selfChosen \<and> \<not> sacramentalSatisfaction selfChosen"
  using assms by blast

lemma a_rebuke_under_natural_law_would_establish_the_natural_obligation_of_the_precise_act_omitted:
  fixes confession :: "'e"
    and rebukedForOmitting naturalPrecept :: "'e \<Rightarrow> bool"
  assumes "rebukedForOmitting confession"
      "(\<forall> x. rebukedForOmitting x \<longrightarrow> naturalPrecept x)"
  shows "naturalPrecept confession"
  using assms by blast

lemma a_practice_found_under_both_laws_would_be_natural_if_continuity_of_name_guaranteed_continuity_of_precept:
  fixes practice :: "'e"
    and inOldLaw inNewLaw naturalPrecept :: "'e \<Rightarrow> bool"
  assumes "inOldLaw practice"
      "inNewLaw practice"
      "(\<forall> x. inOldLaw x \<longrightarrow> inNewLaw x \<longrightarrow> naturalPrecept x)"
  shows "naturalPrecept practice"
  using assms by blast

lemma the_inference_from_jobs_conduct_needs_a_normative_reading_of_that_conduct:
  fixes jobsAcknowledgment :: "'e"
    and observedUnderNaturalLaw commandedByNaturalLaw :: "'e \<Rightarrow> bool"
  assumes "observedUnderNaturalLaw jobsAcknowledgment"
      "(\<forall> x. observedUnderNaturalLaw x \<longrightarrow> commandedByNaturalLaw x)"
  shows "commandedByNaturalLaw jobsAcknowledgment"
  using assms by blast

lemma a_mode_varying_across_communities_fails_the_universality_criterion_invoked_for_natural_law:
  fixes first second :: "'e"
    and modeOfConfession :: "'e \<Rightarrow> 'f"
    and wouldBeNatural :: "bool"
  assumes "modeOfConfession first \<noteq> modeOfConfession second"
      "wouldBeNatural \<longrightarrow> (\<forall> x y. modeOfConfession x = modeOfConfession y)"
  shows "\<not> wouldBeNatural"
  using assms by blast

lemma the_specific_rite_depends_on_an_office_beyond_the_institution_of_natural_law:
  fixes ecclesialKeys :: "'e"
    and naturallyInstituted :: "'e \<Rightarrow> bool"
    and riteNatural :: "bool"
  assumes "\<not> naturallyInstituted ecclesialKeys"
      "riteNatural \<longrightarrow> naturallyInstituted ecclesialKeys"
  shows "\<not> riteNatural"
  using assms by blast

lemma natural_requirements_of_acknowledgment_and_truthfulness_do_not_fix_a_voluntary_sacramental_rite:
  fixes recognition truthfulAnswer sacramentalDisclosure :: "'e"
    and naturallyRequired :: "'e \<Rightarrow> bool"
  assumes "naturallyRequired recognition"
      "naturallyRequired truthfulAnswer"
      "\<not> naturallyRequired sacramentalDisclosure"
  shows "recognition \<noteq> sacramentalDisclosure \<and> truthfulAnswer \<noteq> sacramentalDisclosure"
  using assms by metis

lemma a_sacrificial_disclosure_need_not_specify_the_particular_fault_as_later_confession_does:
  fixes mosaicOffering newConfession :: "'e"
    and outwardlyShowsFault specifiesCircumstances :: "'e \<Rightarrow> bool"
  assumes "outwardlyShowsFault mosaicOffering"
      "outwardlyShowsFault newConfession"
      "\<not> specifiesCircumstances mosaicOffering"
      "specifiesCircumstances newConfession"
  shows "(outwardlyShowsFault mosaicOffering \<and> outwardlyShowsFault newConfession) \<and> mosaicOffering \<noteq> newConfession"
  using assms by metis

lemma refusing_to_deny_a_detected_fault_is_a_more_specific_reading_of_jobs_statement:
  fixes response :: "'e"
    and detectedFault refusesDenial voluntarySacramentalDisclosure :: "'e \<Rightarrow> bool"
  assumes "detectedFault response"
      "refusesDenial response"
      "\<not> voluntarySacramentalDisclosure response"
  shows "(\<exists> x. detectedFault x \<and> refusesDenial x \<and> \<not> voluntarySacramentalDisclosure x)"
  using assms by blast

lemma absence_of_mortal_shipwreck_excludes_the_remedy_only_if_it_has_no_other_object:
  fixes person :: "'e"
    and sufferedShipwreck needsPenance owesConfession :: "'e \<Rightarrow> bool"
  assumes "\<not> sufferedShipwreck person"
      "(\<forall> x. needsPenance x \<longrightarrow> sufferedShipwreck x)"
      "(\<forall> x. owesConfession x \<longrightarrow> needsPenance x)"
  shows "\<not> owesConfession person"
  using assms by blast

lemma absence_of_a_superior_in_one_forum_would_exclude_confession_only_if_that_were_the_relevant_forum:
  fixes prelate :: "'e"
    and worldlySuperior confessesToAnother :: "'e \<Rightarrow> bool"
  assumes "\<not> worldlySuperior prelate"
      "(\<forall> x. confessesToAnother x \<longrightarrow> worldlySuperior x)"
  shows "\<not> confessesToAnother prelate"
  using assms by blast

lemma absence_of_mortal_sin_excludes_the_specific_medicinal_obligation_defined_by_mortal_sin:
  fixes penitent :: "'e"
    and mortalFault medicinallyBound :: "'e \<Rightarrow> bool"
  assumes "\<not> mortalFault penitent"
      "(\<forall> x. medicinallyBound x \<longrightarrow> mortalFault x)"
  shows "\<not> medicinallyBound penitent"
  using assms by blast

lemma an_argument_from_coordinate_parts_needs_a_common_rule_of_obligation:
  fixes person :: "'e"
    and owesContrition owesSatisfaction owesConfession :: "'e \<Rightarrow> bool"
  assumes "owesContrition person"
      "owesSatisfaction person"
      "(\<forall> x. owesContrition x \<longrightarrow> owesSatisfaction x \<longrightarrow> owesConfession x)"
  shows "owesConfession person"
  using assms by blast

lemma the_decretals_rule_applies_to_each_person_who_has_reached_the_age_of_discretion:
  fixes person :: "'e"
    and reachedDiscretion underConfessionPrecept :: "'e \<Rightarrow> bool"
  assumes "reachedDiscretion person"
      "(\<forall> x. reachedDiscretion x \<longrightarrow> underConfessionPrecept x)"
  shows "underConfessionPrecept person"
  using assms by blast

lemma avoiding_mortal_shipwreck_does_not_excise_the_penitential_relevance_of_a_venial_fault:
  fixes person :: "'e"
    and shipwreck venialFault scopeForPenance :: "'e \<Rightarrow> bool"
  assumes "\<not> shipwreck person"
      "venialFault person"
      "(\<forall> x. venialFault x \<longrightarrow> scopeForPenance x)"
  shows "\<not> shipwreck person \<and> scopeForPenance person"
  using assms by blast

lemma two_orders_of_authority_can_place_the_penitent_and_the_confessor_in_opposite_relations:
  fixes prelate confessor :: "'e"
    and aboveInOffice judgesAsMinister :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "aboveInOffice prelate confessor"
      "judgesAsMinister confessor prelate"
  shows "(\<exists> x y. aboveInOffice x y \<and> judgesAsMinister y x)"
  using assms by blast

lemma two_readings_of_the_decree_can_agree_on_presentation_while_differing_on_venial_confession:
  fixes broad narrow :: "'e"
    and requiresPresentation requiresVenialConfession :: "'e \<Rightarrow> bool"
  assumes "requiresPresentation broad"
      "requiresPresentation narrow"
      "requiresVenialConfession broad"
      "\<not> requiresVenialConfession narrow"
  shows "(requiresPresentation broad \<and> requiresPresentation narrow) \<and> broad \<noteq> narrow"
  using assms by metis

end
