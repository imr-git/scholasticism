theory Aquinas_SupplementLimitsAndRequests
  imports Aquinas_SupplementSuccessiveUnions
begin

lemma ritual_unfitness_would_exclude_a_required_act_only_if_every_required_act_preserved_every_liturgical_qualification:
  fixes act :: "'e"
    and required preservesFitness :: "'e \<Rightarrow> bool"
  assumes "\<not> preservesFitness act"
      "(\<forall> x. required x \<longrightarrow> preservesFitness x)"
  shows "\<not> required act"
  using assms by blast

lemma a_request_that_endangers_the_person_falls_outside_a_duty_limited_by_personal_safety:
  fixes request :: "'e"
    and preservesPersonalSafety due :: "'e \<Rightarrow> bool"
  assumes "\<not> preservesPersonalSafety request"
      "(\<forall> x. due x \<longrightarrow> preservesPersonalSafety x)"
  shows "\<not> due request"
  using assms by blast

lemma a_lawful_act_causing_inability_would_be_wrong_only_if_every_such_inability_were_culpably_self_imposed:
  fixes fasting :: "'e"
    and permitted leadsToInability culpable :: "'e \<Rightarrow> bool"
  assumes "permitted fasting \<and> leadsToInability fasting"
      "(\<forall> x. permitted x \<longrightarrow> \<not> culpable x)"
  shows "\<not> ((\<forall> x. leadsToInability x \<longrightarrow> culpable x))"
  using assms by blast

lemma the_objection_from_illness_requires_treating_an_impediment_to_shared_life_as_an_impediment_to_every_incident_of_marriage:
  fixes marriage :: "'e"
    and continuedCohabitation possiblePerformance :: "'e \<Rightarrow> bool"
  assumes "\<not> continuedCohabitation marriage"
      "(\<forall> x. possiblePerformance x \<longrightarrow> continuedCohabitation x)"
  shows "\<not> possiblePerformance marriage"
  using assms by blast

lemma the_analogy_of_debt_requires_an_independent_rule_identifying_what_is_due_between_the_spouses:
  fixes spouse other :: "'e"
    and owes mustRender :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "owes spouse other"
      "(\<forall> x y. owes x y \<longrightarrow> mustRender x y)"
  shows "mustRender spouse other"
  using assms by blast

lemma the_teleological_argument_requires_both_an_assigned_end_and_the_indispensability_of_the_proposed_means:
  fixes marriage :: "'e"
    and realizesAssignedEnd includesObligation :: "'e \<Rightarrow> bool"
  assumes "realizesAssignedEnd marriage"
      "(\<forall> x. realizesAssignedEnd x \<longrightarrow> includesObligation x)"
  shows "includesObligation marriage"
  using assms by blast

lemma the_judges_example_separates_a_required_act_from_eligibility_for_a_further_sacred_office:
  fixes judicialAct :: "'e"
    and requiredByOffice preservesLiturgicalFitness :: "'e \<Rightarrow> bool"
  assumes "requiredByOffice judicialAct \<and> \<not> preservesLiturgicalFitness judicialAct"
  shows "\<not> ((\<forall> x. requiredByOffice x \<longrightarrow> preservesLiturgicalFitness x))"
  using assms by blast

lemma what_exceeds_the_limit_set_by_preservation_of_the_other_person_is_an_unjust_exaction_in_the_texts_account:
  fixes demand :: "'e"
    and exceedsLimit unjustExaction actuallyOwed :: "'e \<Rightarrow> bool"
  assumes "exceedsLimit demand"
      "(\<forall> x. exceedsLimit x \<longrightarrow> unjustExaction x)"
      "(\<forall> x. unjustExaction x \<longrightarrow> \<not> actuallyOwed x)"
  shows "unjustExaction demand \<and> \<not> actuallyOwed demand"
  using assms by blast

lemma inability_after_prior_fulfilment_and_inability_from_an_innocent_external_cause_do_not_ground_fault_but_the_sources_illicit_cause_does:
  fixes earlierFulfilment lawfulCause illicitCause :: "'e"
    and culpableCause :: "'e \<Rightarrow> bool"
  assumes "\<not> culpableCause earlierFulfilment"
      "\<not> culpableCause lawfulCause"
      "culpableCause illicitCause"
  shows "earlierFulfilment \<noteq> illicitCause \<and> lawfulCause \<noteq> illicitCause"
  using assms by auto

lemma ending_a_betrothal_and_releasing_a_person_from_cohabitation_do_not_entail_dissolution_of_an_existing_marriage:
  fixes condition :: "'e"
    and endsBetrothal endsMarriage excusesSharedResidence :: "'e \<Rightarrow> bool"
  assumes "endsBetrothal condition \<and> \<not> endsMarriage condition \<and> excusesSharedResidence condition"
  shows "(endsBetrothal condition \<and> excusesSharedResidence condition) \<and> \<not> endsMarriage condition"
  using assms by blast

lemma a_duty_at_a_determinate_time_requires_spoken_words_only_if_words_alone_can_identify_that_time:
  fixes occasion :: "'e"
    and dueNow expressRequest :: "'e \<Rightarrow> bool"
  assumes "\<not> expressRequest occasion"
      "(\<forall> x. dueNow x \<longrightarrow> expressRequest x)"
  shows "\<not> dueNow occasion"
  using assms by blast

lemma a_default_presumption_cannot_determine_what_someone_wants_in_the_face_of_contrary_evidence:
  fixes person :: "'e"
    and absentSpeech actuallyWishesContinence :: "'e \<Rightarrow> bool"
  assumes "absentSpeech person \<and> \<not> actuallyWishesContinence person"
  shows "\<not> ((\<forall> x. absentSpeech x \<longrightarrow> actuallyWishesContinence x))"
  using assms by blast

lemma the_analogy_of_service_without_instructions_depends_on_the_premise_that_no_duty_of_service_can_become_known_in_another_way:
  fixes occasion :: "'e"
    and commanded dutyKnown :: "'e \<Rightarrow> bool"
  assumes "\<not> commanded occasion"
      "(\<forall> x. dutyKnown x \<longrightarrow> commanded x)"
  shows "\<not> dutyKnown occasion"
  using assms by blast

lemma a_qualified_permission_to_counsel_postponement_does_not_make_every_instance_of_nonperformance_permissible:
  fixes first second :: "'e"
    and mayPostpone :: "'e \<Rightarrow> bool"
  assumes "mayPostpone first"
      "\<not> mayPostpone second"
  shows "((\<exists> x. mayPostpone x)) \<and> \<not> ((\<forall> x. mayPostpone x))"
  using assms by blast

lemma the_medical_analogy_shows_that_some_entrusted_duties_can_be_known_without_an_explicit_request:
  fixes exampleCase :: "'e"
    and hasEntrustedDuty expressRequest :: "'e \<Rightarrow> bool"
  assumes "hasEntrustedDuty exampleCase \<and> \<not> expressRequest exampleCase"
  shows "\<not> ((\<forall> x. hasEntrustedDuty x \<longrightarrow> expressRequest x))"
  using assms by blast

lemma the_comparison_with_a_superior_addresses_the_absence_of_a_request_but_does_not_identify_the_spouses_will:
  fixes duty :: "'e"
    and triggered spokenRequest :: "'e \<Rightarrow> bool"
  assumes "triggered duty \<and> \<not> spokenRequest duty"
  shows "\<not> ((\<forall> x. triggered x \<longrightarrow> spokenRequest x))"
  using assms by blast

lemma an_occasion_can_be_identified_by_specific_evidence_even_where_there_has_been_no_verbal_request:
  fixes occasion :: "'e"
    and expressedInWords knownBySigns relevantTime :: "'e \<Rightarrow> bool"
  assumes "\<not> expressedInWords occasion"
      "knownBySigns occasion"
      "(\<forall> x. knownBySigns x \<longrightarrow> relevantTime x)"
  shows "relevantTime occasion \<and> \<not> expressedInWords occasion"
  using assms by blast

lemma a_presumption_licensed_only_in_the_absence_of_counterevidence_cannot_survive_observed_counterevidence:
  fixes caseAtIssue :: "'e"
    and presumptionAvailable contraryEvidence :: "'e \<Rightarrow> bool"
  assumes "contraryEvidence caseAtIssue"
      "(\<forall> x. presumptionAvailable x \<longrightarrow> \<not> contraryEvidence x)"
  shows "\<not> presumptionAvailable caseAtIssue"
  using assms by blast

lemma the_sources_imminent_danger_example_refutes_an_absolute_rule_that_no_service_is_due_without_being_observed_or_ordered:
  fixes occasion :: "'e"
    and imminentDanger explicitOrder mustAssist :: "'e \<Rightarrow> bool"
  assumes "imminentDanger occasion"
      "\<not> explicitOrder occasion"
      "(\<forall> x. imminentDanger x \<longrightarrow> mustAssist x)"
  shows "mustAssist occasion \<and> \<not> explicitOrder occasion"
  using assms by blast

lemma the_historical_permission_to_discuss_postponement_is_limited_by_a_reason_and_by_moderation:
  fixes request :: "'e"
    and permissibleDiscussion reasonableGround moderate :: "'e \<Rightarrow> bool"
  assumes "permissibleDiscussion request"
      "(\<forall> x. permissibleDiscussion x \<longrightarrow> reasonableGround x)"
      "(\<forall> x. permissibleDiscussion x \<longrightarrow> moderate x)"
  shows "reasonableGround request \<and> moderate request"
  using assms by blast

end
