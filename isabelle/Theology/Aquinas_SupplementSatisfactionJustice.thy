theory Aquinas_SupplementSatisfactionJustice
  imports Aquinas_SupplementSealAndEvidence
begin

lemma treating_what_is_due_as_incompatible_with_merit_would_exclude_satisfaction_from_virtuous_acts:
  fixes satisfaction :: "'e"
    and owed meritorious actOfVirtue :: "'e \<Rightarrow> bool"
  assumes "owed satisfaction"
      "(\<forall> x. owed x \<longrightarrow> \<not> meritorious x)"
      "(\<forall> x. actOfVirtue x \<longrightarrow> meritorious x)"
  shows "\<not> actOfVirtue satisfaction"
  using assms by blast

lemma involuntary_suffering_would_exclude_a_virtuous_act_only_if_the_sufferer_were_the_relevant_agent:
  fixes penalty :: "'e"
    and voluntaryForSufferer virtuousExecution :: "'e \<Rightarrow> bool"
  assumes "\<not> voluntaryForSufferer penalty"
      "(\<forall> x. virtuousExecution x \<longrightarrow> voluntaryForSufferer x)"
  shows "\<not> virtuousExecution penalty"
  using assms by blast

lemma making_the_exterior_work_primary_in_one_respect_would_exclude_choice_only_under_an_exclusive_reading:
  fixes satisfaction :: "'e"
    and exteriorWorkMain chosen :: "'e \<Rightarrow> bool"
  assumes "exteriorWorkMain satisfaction"
      "(\<forall> x. exteriorWorkMain x \<longrightarrow> \<not> chosen x)"
  shows "\<not> chosen satisfaction"
  using assms by blast

lemma membership_in_the_acts_of_the_virtue_of_penance_identifies_satisfaction_as_virtuous:
  fixes satisfaction :: "'e"
    and penance :: "'f"
    and actOf :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and virtue :: "'f \<Rightarrow> bool"
  assumes "actOf satisfaction penance"
      "virtue penance"
  shows "(\<exists> v. virtue v \<and> actOf satisfaction v)"
  using assms by blast

lemma the_contrary_to_fault_must_be_a_virtuous_act_under_the_stated_removal_rule:
  fixes satisfaction :: "'e"
    and undoesSin virtuous :: "'e \<Rightarrow> bool"
  assumes "undoesSin satisfaction"
      "(\<forall> x. undoesSin x \<longrightarrow> virtuous x)"
  shows "virtuous satisfaction"
  using assms by blast

lemma acting_willingly_can_make_an_owed_performance_eligible_for_merit:
  fixes payment :: "'e"
    and owed actsWillingly canMerit :: "'e \<Rightarrow> bool"
  assumes "owed payment"
      "actsWillingly payment"
      "(\<forall> x. actsWillingly x \<longrightarrow> canMerit x)"
  shows "owed payment \<and> canMerit payment"
  using assms by blast

lemma a_judges_willing_execution_and_a_patients_unwilling_endurance_can_belong_to_the_same_event:
  fixes judge offender :: "'e"
    and event :: "'f"
    and willsPerformance :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "willsPerformance judge event"
      "\<not> willsPerformance offender event"
  shows "judge \<noteq> offender"
  using assms by metis

lemma choice_and_an_outward_object_can_be_principal_under_different_descriptions:
  fixes satisfaction :: "'e"
    and chosen governingExteriorMeasure :: "'e \<Rightarrow> bool"
  assumes "chosen satisfaction"
      "governingExteriorMeasure satisfaction"
  shows "(\<exists> x. chosen x \<and> governingExteriorMeasure x)"
  using assms by blast

lemma reconciliation_as_an_end_would_classify_satisfaction_as_charity_alone_only_if_end_and_eliciting_object_coincided:
  fixes satisfaction :: "'e"
    and aimsAtFriendship elicitedByCharityAlone :: "'e \<Rightarrow> bool"
  assumes "aimsAtFriendship satisfaction"
      "(\<forall> x. aimsAtFriendship x \<longrightarrow> elicitedByCharityAlone x)"
  shows "elicitedByCharityAlone satisfaction"
  using assms by blast

lemma excluding_justice_from_operations_on_passions_would_require_an_unqualified_limit_to_its_effects:
  fixes satisfaction :: "'e"
    and restrainsPassions actOfJustice :: "'e \<Rightarrow> bool"
  assumes "restrainsPassions satisfaction"
      "(\<forall> x. actOfJustice x \<longrightarrow> \<not> restrainsPassions x)"
  shows "\<not> actOfJustice satisfaction"
  using assms by blast

lemma anticipatory_caution_would_exclude_justice_only_if_it_belonged_exclusively_to_prudence:
  fixes satisfaction :: "'e"
    and includesCaution actOfJustice :: "'e \<Rightarrow> bool"
  assumes "includesCaution satisfaction"
      "(\<forall> x. includesCaution x \<longrightarrow> \<not> actOfJustice x)"
  shows "\<not> actOfJustice satisfaction"
  using assms by blast

lemma honor_as_a_debt_falls_under_justice_under_the_criterion_invoked_with_anselm:
  fixes satisfaction :: "'e"
    and rendersWhatIsDue actOfJustice :: "'e \<Rightarrow> bool"
  assumes "rendersWhatIsDue satisfaction"
      "(\<forall> x. rendersWhatIsDue x \<longrightarrow> actOfJustice x)"
  shows "actOfJustice satisfaction"
  using assms by blast

lemma reestablishing_equality_between_reparation_and_offense_supplies_the_mark_of_justice:
  fixes act :: "'e"
    and restoresProportion fallsUnderJustice :: "'e \<Rightarrow> bool"
  assumes "restoresProportion act"
      "(\<forall> x. restoresProportion x \<longrightarrow> fallsUnderJustice x)"
  shows "fallsUnderJustice act"
  using assms by blast

lemma reparation_can_be_elicited_by_justice_and_commanded_by_charity:
  fixes satisfaction :: "'e"
    and justice charity :: "'f"
    and elicitedBy commandedBy :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "elicitedBy satisfaction justice"
      "commandedBy satisfaction charity"
  shows "(\<exists> x y. elicitedBy satisfaction x \<and> commandedBy satisfaction y)"
  using assms by blast

lemma justice_can_reach_a_passion_indirectly_as_the_cause_of_an_unjust_operation:
  fixes passion operation :: "'e"
    and causes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and matterOfJustice indirectlyAddressed :: "'e \<Rightarrow> bool"
  assumes "causes passion operation"
      "matterOfJustice operation"
      "(\<forall> x y. causes x y \<longrightarrow> matterOfJustice y \<longrightarrow> indirectlyAddressed x)"
  shows "indirectlyAddressed passion"
  using assms by blast

lemma prudential_determination_can_belong_to_an_act_of_justice:
  fixes act :: "'e"
    and justAct prudentiallyMeasured usesCaution :: "'e \<Rightarrow> bool"
  assumes "justAct act"
      "(\<forall> x. justAct x \<longrightarrow> prudentiallyMeasured x)"
      "(\<forall> x. prudentiallyMeasured x \<longrightarrow> usesCaution x)"
  shows "justAct act \<and> usesCaution act"
  using assms by blast

lemma requiring_elimination_of_every_cause_would_make_satisfaction_impossible_while_the_remote_inclination_persists:
  fixes remote :: "'e"
    and causeOfFault removedBySatisfaction :: "'e \<Rightarrow> bool"
  assumes "causeOfFault remote"
      "\<not> removedBySatisfaction remote"
  shows "\<not> ((\<forall> x. causeOfFault x \<longrightarrow> removedBySatisfaction x))"
  using assms by blast

lemma inability_to_remove_a_fault_unaided_does_not_imply_inability_to_remove_its_occasion_without_a_causal_strength_rule:
  fixes person :: "'e"
    and canRemoveFaultUnaided canRemoveOccasionUnaided :: "'e \<Rightarrow> bool"
  assumes "\<not> canRemoveFaultUnaided person"
      "(\<forall> x. canRemoveOccasionUnaided x \<longrightarrow> canRemoveFaultUnaided x)"
  shows "\<not> canRemoveOccasionUnaided person"
  using assms by blast

lemma exclusive_reference_to_the_past_would_rule_out_every_preservative_feature:
  fixes satisfaction :: "'e"
    and onlyRetrospective guardsAgainstSuggestions :: "'e \<Rightarrow> bool"
  assumes "onlyRetrospective satisfaction"
      "(\<forall> x. onlyRetrospective x \<longrightarrow> \<not> guardsAgainstSuggestions x)"
  shows "\<not> guardsAgainstSuggestions satisfaction"
  using assms by blast

lemma omission_of_explicit_reference_to_the_past_would_be_fatal_only_if_every_definition_had_to_name_it:
  fixes wordingOfDefinition :: "'e"
    and namesPrecedingOffense adequate :: "'e \<Rightarrow> bool"
  assumes "\<not> namesPrecedingOffense wordingOfDefinition"
      "(\<forall> x. adequate x \<longrightarrow> namesPrecedingOffense x)"
  shows "\<not> adequate wordingOfDefinition"
  using assms by blast

lemma different_characteristics_in_two_definitions_would_be_inconsistent_only_under_a_completeness_requirement:
  fixes augustine anselm :: "'e"
    and namesPreventiveAction adequate :: "'e \<Rightarrow> bool"
  assumes "namesPreventiveAction augustine"
      "\<not> namesPreventiveAction anselm"
      "(\<forall> x y. adequate x \<longrightarrow> adequate y \<longrightarrow> (namesPreventiveAction x \<longleftrightarrow> namesPreventiveAction y))"
  shows "\<not> (adequate augustine \<and> adequate anselm)"
  using assms by blast

lemma an_innocent_person_rendering_due_honor_refutes_an_unqualified_identification_with_penitential_satisfaction:
  fixes innocent :: "'e"
    and rendersHonor makesReparation :: "'e \<Rightarrow> bool"
  assumes "rendersHonor innocent"
      "\<not> makesReparation innocent"
  shows "\<not> ((\<forall> x. rendersHonor x \<longrightarrow> makesReparation x))"
  using assms by blast

lemma removing_proximate_occasions_is_compatible_with_persistence_of_a_remote_inclination:
  fixes occasion root :: "'e"
    and removed :: "'e \<Rightarrow> bool"
  assumes "removed occasion"
      "\<not> removed root"
  shows "occasion \<noteq> root"
  using assms by metis

lemma an_occasion_without_a_necessary_consequence_is_not_a_sufficient_cause_of_moral_fault:
  fixes caseOfTemptation :: "'e"
    and occasion commitsFault :: "'e \<Rightarrow> bool"
  assumes "occasion caseOfTemptation"
      "\<not> commitsFault caseOfTemptation"
  shows "\<not> ((\<forall> x. occasion x \<longrightarrow> commitsFault x))"
  using assms by blast

lemma primary_compensation_and_consequential_prevention_can_belong_to_one_work:
  fixes work :: "'e"
    and compensatesPast preservesFuture :: "'e \<Rightarrow> bool"
  assumes "compensatesPast work"
      "preservesFuture work"
  shows "(\<exists> x. compensatesPast x \<and> preservesFuture x)"
  using assms by blast

lemma preventing_a_recurrence_and_rejecting_a_prior_fault_can_concern_the_same_occasions_in_opposite_orders:
  fixes formerFault occasion :: "'e"
    and repudiatesBecause avoidsToPrevent :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "repudiatesBecause occasion formerFault"
      "avoidsToPrevent occasion formerFault"
  shows "(\<exists> x y. repudiatesBecause x y \<and> avoidsToPrevent x y)"
  using assms by blast

lemma different_aspects_can_be_true_of_one_thing_without_two_descriptions_being_identical:
  fixes satisfaction :: "'e"
    and cure prevention :: "'f"
    and hasAspect :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "hasAspect satisfaction cure"
      "hasAspect satisfaction prevention"
      "cure \<noteq> prevention"
  shows "(\<exists> x y. x \<noteq> y \<and> hasAspect satisfaction x \<and> hasAspect satisfaction y)"
  using assms by blast

lemma honor_owed_because_of_fault_presupposes_a_fault_in_a_way_general_worship_does_not:
  fixes innocent :: "'e"
    and guiltyOfEarlierFault owesReparativeHonor :: "'e \<Rightarrow> bool"
  assumes "\<not> guiltyOfEarlierFault innocent"
      "(\<forall> x. owesReparativeHonor x \<longrightarrow> guiltyOfEarlierFault x)"
  shows "\<not> owesReparativeHonor innocent"
  using assms by blast

end
