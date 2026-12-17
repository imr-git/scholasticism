theory Aquinas_SupplementMarriageLaw
  imports Aquinas_SupplementBond
begin

lemma a_limited_marital_claim_presupposes_preservation_of_the_person:
  fixes act :: "'e"
    and endangersPerson preservesPerson dueUnderClaim :: "'e \<Rightarrow> bool"
  assumes "endangersPerson act"
      "(\<forall> x. endangersPerson x \<longrightarrow> \<not> preservesPerson x)"
      "(\<forall> x. dueUnderClaim x \<longrightarrow> preservesPerson x)"
  shows "\<not> dueUnderClaim act"
  using assms by blast

lemma an_expressed_sign_can_convey_a_request_without_words:
  fixes request :: "'e"
    and clearSign verbal conveyed :: "'e \<Rightarrow> bool"
  assumes "clearSign request"
      "\<not> verbal request"
      "(\<forall> x. clearSign x \<longrightarrow> conveyed x)"
  shows "conveyed request \<and> \<not> verbal request"
  using assms by blast

lemma two_grounds_for_a_rule_can_have_different_periods_of_application:
  fixes caseOfLaw :: "'e"
    and formerCeremony allegedNaturalGround bindingFromCeremony bindingFromOtherGround :: "'e \<Rightarrow> bool"
  assumes "formerCeremony caseOfLaw"
      "allegedNaturalGround caseOfLaw"
      "(\<forall> x. formerCeremony x \<longrightarrow> \<not> bindingFromCeremony x)"
      "(\<forall> x. allegedNaturalGround x \<longrightarrow> bindingFromOtherGround x)"
  shows "\<not> bindingFromCeremony caseOfLaw \<and> bindingFromOtherGround caseOfLaw"
  using assms by blast

lemma a_contingent_further_event_differs_from_a_present_danger_to_the_person:
  fixes present possible :: "'e"
    and harmCertain harmOnlyIfConception :: "'e \<Rightarrow> bool"
  assumes "harmCertain present"
      "harmOnlyIfConception possible"
      "(\<forall> x. harmOnlyIfConception x \<longrightarrow> \<not> harmCertain x)"
  shows "harmCertain present \<and> \<not> harmCertain possible"
  using assms by blast

lemma reciprocal_obligation_can_be_stated_for_different_assigned_roles:
  fixes husband wife :: "'e"
    and role :: "'e \<Rightarrow> 'f"
    and obligedInRole :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> x. obligedInRole x (role x))"
      "role husband \<noteq> role wife"
  shows "obligedInRole husband (role husband) \<and> obligedInRole wife (role wife) \<and> role husband \<noteq> role wife"
  using assms by blast

lemma a_previous_mutual_claim_limits_the_scope_of_a_unilateral_vow:
  fixes vow :: "'e"
    and affectsAnother consentGiven validUnilateral :: "'e \<Rightarrow> bool"
  assumes "affectsAnother vow"
      "\<not> consentGiven vow"
      "(\<forall> x. affectsAnother x \<longrightarrow> validUnilateral x \<longrightarrow> consentGiven x)"
  shows "\<not> validUnilateral vow"
  using assms by blast

lemma a_time_assigned_to_contemplation_supplies_a_distinct_prudential_reason:
  fixes day :: "'e"
    and assignedToPrayer requiresReadiness activityImpairsReadiness :: "'e \<Rightarrow> bool"
  assumes "assignedToPrayer day"
      "(\<forall> x. assignedToPrayer x \<longrightarrow> requiresReadiness x)"
      "activityImpairsReadiness day"
  shows "requiresReadiness day \<and> activityImpairsReadiness day"
  using assms by blast

lemma an_accidental_circumstance_need_not_change_the_species_of_a_fault:
  fixes festalTiming :: "'e"
    and accidental changesSpecies makesMortalByItself :: "'e \<Rightarrow> bool"
  assumes "accidental festalTiming"
      "(\<forall> x. accidental x \<longrightarrow> \<not> changesSpecies x)"
      "(\<forall> x. makesMortalByItself x \<longrightarrow> changesSpecies x)"
  shows "\<not> makesMortalByItself festalTiming"
  using assms by blast

lemma a_time_independent_claim_can_remain_subject_to_a_manner_condition:
  fixes occasion :: "'e"
    and manner :: "'f"
    and inappropriate :: "'f \<Rightarrow> bool"
    and requiredNow :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "inappropriate manner"
      "(\<forall> t m. requiredNow t m \<longrightarrow> \<not> inappropriate m)"
  shows "\<not> requiredNow occasion manner"
  using assms by blast

lemma a_seasonal_restriction_on_solemnity_can_be_grounded_in_preparation:
  fixes season :: "'e"
    and preparatory solemnityDistracts reserveSolemnity :: "'e \<Rightarrow> bool"
  assumes "preparatory season"
      "solemnityDistracts season"
      "(\<forall> x. preparatory x \<longrightarrow> solemnityDistracts x \<longrightarrow> reserveSolemnity x)"
  shows "reserveSolemnity season"
  using assms by blast

lemma an_arrangement_can_satisfy_one_end_and_frustrate_another:
  fixes arrangement :: "'e"
    and possibleOffspring perfectOneToOneSign fullyRealizesEnds :: "'e \<Rightarrow> bool"
  assumes "possibleOffspring arrangement"
      "\<not> perfectOneToOneSign arrangement"
      "(\<forall> x. fullyRealizesEnds x \<longrightarrow> perfectOneToOneSign x)"
  shows "possibleOffspring arrangement \<and> \<not> fullyRealizesEnds arrangement"
  using assms by blast

lemma a_dispensation_in_a_secondary_rule_presupposes_the_higher_end:
  fixes circumstance :: "'e"
    and exceptionalNeed servesPrimaryEnd mayDispenseSecondary :: "'e \<Rightarrow> bool"
  assumes "exceptionalNeed circumstance"
      "servesPrimaryEnd circumstance"
      "(\<forall> x. exceptionalNeed x \<longrightarrow> servesPrimaryEnd x \<longrightarrow> mayDispenseSecondary x)"
  shows "mayDispenseSecondary circumstance"
  using assms by blast

lemma the_sources_educational_argument_requires_an_enduring_partnership:
  fixes transientUnion :: "'e"
    and enduringCare sufficientForEducation satisfiesNaturalOrder :: "'e \<Rightarrow> bool"
  assumes "\<not> enduringCare transientUnion"
      "(\<forall> x. sufficientForEducation x \<longrightarrow> enduringCare x)"
      "(\<forall> x. satisfiesNaturalOrder x \<longrightarrow> sufficientForEducation x)"
  shows "\<not> satisfiesNaturalOrder transientUnion"
  using assms by blast

lemma a_grave_failure_of_the_parental_end_enters_the_sources_classification:
  fixes act :: "'e"
    and defeatsParentalDuty conflictsWithCharity graveByKind :: "'e \<Rightarrow> bool"
  assumes "defeatsParentalDuty act"
      "(\<forall> x. defeatsParentalDuty x \<longrightarrow> conflictsWithCharity x)"
      "(\<forall> x. conflictsWithCharity x \<longrightarrow> graveByKind x)"
  shows "graveByKind act"
  using assms by blast

lemma the_name_concubine_can_track_a_secondary_social_difference:
  fixes woman :: "'e"
    and bindingUnion fullSocialStanding calledConcubine :: "'e \<Rightarrow> bool"
  assumes "bindingUnion woman"
      "\<not> fullSocialStanding woman"
      "(\<forall> x. bindingUnion x \<longrightarrow> \<not> fullSocialStanding x \<longrightarrow> calledConcubine x)"
  shows "bindingUnion woman \<and> calledConcubine woman"
  using assms by blast

lemma a_requirement_of_an_integral_sign_explains_a_rule_of_irregularity:
  fixes cleric :: "'e"
    and repeatedMarriage integralSign meetsSignRequirement :: "'e \<Rightarrow> bool"
  assumes "repeatedMarriage cleric"
      "(\<forall> x. repeatedMarriage x \<longrightarrow> \<not> integralSign x)"
      "(\<forall> x. meetsSignRequirement x \<longrightarrow> integralSign x)"
  shows "\<not> meetsSignRequirement cleric"
  using assms by blast

lemma a_secondary_irregularity_can_depend_on_resemblance_to_a_sacrament:
  fixes caseOfResemblance :: "'e"
    and fullSacrament resemblesSign irregularByAnalogy :: "'e \<Rightarrow> bool"
  assumes "\<not> fullSacrament caseOfResemblance"
      "resemblesSign caseOfResemblance"
      "(\<forall> x. resemblesSign x \<longrightarrow> irregularByAnalogy x)"
  shows "irregularByAnalogy caseOfResemblance \<and> \<not> fullSacrament caseOfResemblance"
  using assms by blast

lemma a_two_sided_sign_can_fail_at_either_endpoint:
  fixes signCase :: "'e"
    and unityOnFirst unityOnSecond completeSign :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. completeSign x \<longrightarrow> unityOnFirst x \<and> unityOnSecond x)"
      "\<not> unityOnFirst signCase \<or> \<not> unityOnSecond signCase"
  shows "\<not> completeSign signCase"
  using assms by blast

lemma removal_of_fault_need_not_remove_an_irregularity_grounded_in_marriage:
  fixes baptized :: "'e"
    and priorMarriage persists irregular faultRemitted :: "'e \<Rightarrow> bool"
  assumes "priorMarriage baptized"
      "(\<forall> x. priorMarriage x \<longrightarrow> persists x)"
      "(\<forall> x. persists x \<longrightarrow> irregular x)"
      "faultRemitted baptized"
  shows "faultRemitted baptized \<and> irregular baptized"
  using assms by blast

lemma a_dispensable_bar_can_coexist_with_the_character_conferred:
  fixes ordinand :: "'e"
    and ecclesialBar receivesCharacter dispensable :: "'e \<Rightarrow> bool"
  assumes "ecclesialBar ordinand"
      "receivesCharacter ordinand"
      "(\<forall> x. ecclesialBar x \<longrightarrow> dispensable x)"
  shows "receivesCharacter ordinand \<and> dispensable ordinand"
  using assms by blast

lemma an_enduring_common_good_enters_the_argument_for_a_lasting_union:
  fixes household :: "'e"
    and enduringCommonGood continuingCooperation lastingPartnership :: "'e \<Rightarrow> bool"
  assumes "enduringCommonGood household"
      "(\<forall> x. enduringCommonGood x \<longrightarrow> continuingCooperation x)"
      "(\<forall> x. continuingCooperation x \<longrightarrow> lastingPartnership x)"
  shows "lastingPartnership household"
  using assms by blast

lemma secondary_precepts_admit_a_distinct_dispensation_argument:
  fixes rule :: "'e"
    and secondary extraordinaryGround canBeDispensed :: "'e \<Rightarrow> bool"
  assumes "secondary rule"
      "extraordinaryGround rule"
      "(\<forall> x. secondary x \<longrightarrow> extraordinaryGround x \<longrightarrow> canBeDispensed x)"
  shows "canBeDispensed rule"
  using assms by blast

lemma penal_toleration_and_moral_authorization_are_distinct_readings:
  fixes tolerated dispensed :: "'e"
    and noLegalPenalty morallyAuthorized :: "'e \<Rightarrow> bool"
  assumes "noLegalPenalty tolerated"
      "\<not> morallyAuthorized tolerated"
      "morallyAuthorized dispensed"
  shows "((\<exists> x. noLegalPenalty x \<and> \<not> morallyAuthorized x)) \<and> ((\<exists> x. morallyAuthorized x))"
  using assms by blast

lemma the_two_readings_of_repudiation_turn_on_continuance_of_the_first_bond:
  fixes strict dispensed :: "'e"
    and firstBond freed mayWedAnother :: "'e \<Rightarrow> bool"
  assumes "firstBond strict"
      "freed dispensed"
      "(\<forall> x. firstBond x \<longrightarrow> \<not> mayWedAnother x)"
      "(\<forall> x. freed x \<longrightarrow> mayWedAnother x)"
  shows "\<not> mayWedAnother strict \<and> mayWedAnother dispensed"
  using assms by blast

lemma polygyny_and_polyandry_have_different_permissions_in_the_first_opinion:
  fixes husband wife :: "'e"
    and mayHavePluralSpouses :: "'e \<Rightarrow> bool"
  assumes "mayHavePluralSpouses husband"
      "\<not> mayHavePluralSpouses wife"
  shows "\<not> ((\<forall> x y. mayHavePluralSpouses x \<longrightarrow> mayHavePluralSpouses y))"
  using assms by blast

lemma an_established_custom_need_not_be_upright_conduct:
  fixes practice :: "'e"
    and customary upright :: "'e \<Rightarrow> bool"
  assumes "customary practice"
      "\<not> upright practice"
  shows "\<not> ((\<forall> x. customary x \<longrightarrow> upright x))"
  using assms by blast

lemma a_stricter_teaching_may_correct_an_earlier_misreading:
  fixes practice :: "'e"
    and thoughtPermitted previouslyLicit :: "'e \<Rightarrow> bool"
  assumes "thoughtPermitted practice"
      "\<not> previouslyLicit practice"
  shows "\<not> ((\<forall> x. thoughtPermitted x \<longrightarrow> previouslyLicit x))"
  using assms by blast

lemma cessation_of_a_dispensation_changes_the_scope_of_a_later_prohibition:
  fixes oldPeriod newPeriod :: "'e"
    and dispensationActive blockedByNewRule :: "'e \<Rightarrow> bool"
  assumes "dispensationActive oldPeriod"
      "blockedByNewRule newPeriod"
      "(\<forall> x. blockedByNewRule x \<longrightarrow> \<not> dispensationActive x)"
  shows "\<not> blockedByNewRule oldPeriod \<and> \<not> dispensationActive newPeriod"
  using assms by blast

lemma an_assessment_of_impurity_need_not_imply_moral_guilt:
  fixes person :: "'e"
    and classifiedImpure guilty :: "'e \<Rightarrow> bool"
  assumes "classifiedImpure person"
      "\<not> guilty person"
  shows "\<not> ((\<forall> x. classifiedImpure x \<longrightarrow> guilty x))"
  using assms by blast

lemma a_permitted_repudiation_can_have_mandatory_procedural_consequences:
  fixes caseOfRepudiation :: "'e"
    and permitted requiresDocument forbidsReturn :: "'e \<Rightarrow> bool"
  assumes "permitted caseOfRepudiation"
      "(\<forall> x. permitted x \<longrightarrow> requiresDocument x \<and> forbidsReturn x)"
  shows "requiresDocument caseOfRepudiation \<and> forbidsReturn caseOfRepudiation"
  using assms by blast

lemma the_remote_cause_of_hatred_differs_from_the_immediate_reason_for_permission:
  fixes circumstance hatred danger :: "'e"
    and contributes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "contributes circumstance hatred"
      "contributes hatred danger"
  shows "(\<exists> intermediate. contributes circumstance intermediate \<and> contributes intermediate danger)"
  using assms by blast

lemma preparation_of_a_document_can_introduce_an_opportunity_for_reconsideration:
  fixes caseOfWriting :: "'e"
    and needsScribe incursDelay opportunityForCounsel :: "'e \<Rightarrow> bool"
  assumes "needsScribe caseOfWriting"
      "(\<forall> x. needsScribe x \<longrightarrow> incursDelay x)"
      "(\<forall> x. incursDelay x \<longrightarrow> opportunityForCounsel x)"
  shows "opportunityForCounsel caseOfWriting"
  using assms by blast

lemma adoption_separates_legal_filiation_from_natural_generation:
  fixes child :: "'e"
    and legalFiliation biologicalFiliation :: "'e \<Rightarrow> bool"
  assumes "legalFiliation child"
      "\<not> biologicalFiliation child"
  shows "\<not> ((\<forall> x. legalFiliation x \<longrightarrow> biologicalFiliation x))"
  using assms by blast

lemma limits_on_inheritance_do_not_cancel_the_parents_duty_of_support:
  fixes child :: "'e"
    and excludedFromInheritance parentsOweNecessaries :: "'e \<Rightarrow> bool"
  assumes "excludedFromInheritance child"
      "parentsOweNecessaries child"
  shows "\<not> ((\<forall> x. excludedFromInheritance x \<longrightarrow> \<not> parentsOweNecessaries x))"
  using assms by blast

lemma a_later_legal_act_changes_status_without_changing_the_fact_of_birth:
  fixes child :: "'e"
    and bornInMarriage recognizedLegally validInstrument :: "'e \<Rightarrow> bool"
  assumes "\<not> bornInMarriage child"
      "validInstrument child"
      "(\<forall> x. validInstrument x \<longrightarrow> recognizedLegally x)"
  shows "recognizedLegally child \<and> \<not> bornInMarriage child"
  using assms by blast

end
