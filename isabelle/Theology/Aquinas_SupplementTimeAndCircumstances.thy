theory Aquinas_SupplementTimeAndCircumstances
  imports Aquinas_SupplementProportionAndVows
begin

lemma the_need_for_a_remedy_implies_a_specific_course_only_under_the_additional_assumption_that_no_other_remedy_is_available:
  fixes day :: "'e"
    and needForRemedy onlyMaritalRemedy requiredByNeed :: "'e \<Rightarrow> bool"
  assumes "needForRemedy day"
      "onlyMaritalRemedy day"
      "(\<forall> d. needForRemedy d \<longrightarrow> onlyMaritalRemedy d \<longrightarrow> requiredByNeed d)"
  shows "requiredByNeed day"
  using assms by blast

lemma a_day_with_particular_hours_assigned_to_prayer_may_still_have_a_whole_day_requirement_of_readiness:
  fixes hour :: "'e"
    and appointedPrayerHour maintainReadiness :: "'e \<Rightarrow> bool"
  assumes "\<not> appointedPrayerHour hour"
      "maintainReadiness hour"
  shows "\<not> ((\<forall> t. \<not> appointedPrayerHour t \<longrightarrow> \<not> maintainReadiness t))"
  using assms by blast

lemma the_analogy_of_sacred_time_and_place_depends_on_their_common_dedication:
  fixes place feast :: "'e"
    and dedicated incompatibleWithUse :: "'e \<Rightarrow> bool"
  assumes "dedicated place"
      "dedicated feast"
      "(\<forall> x. dedicated x \<longrightarrow> incompatibleWithUse x)"
  shows "incompatibleWithUse place \<and> incompatibleWithUse feast"
  using assms by blast

lemma one_other_available_remedy_defeats_the_claim_that_the_proposed_remedy_is_indispensable:
  fixes prayer proposed :: "'e"
    and availableRemedy :: "'e \<Rightarrow> bool"
  assumes "availableRemedy prayer"
      "prayer \<noteq> proposed"
  shows "\<not> ((\<forall> x. availableRemedy x \<longrightarrow> x = proposed))"
  using assms by blast

lemma readiness_throughout_the_dedicated_day_coexists_with_the_absence_of_an_obligation_to_pray_at_every_hour:
  fixes hour :: "'e"
    and onFeast prayNow stayReady :: "'e \<Rightarrow> bool"
  assumes "onFeast hour"
      "\<not> prayNow hour"
      "(\<forall> x. onFeast x \<longrightarrow> stayReady x)"
  shows "stayReady hour \<and> \<not> prayNow hour"
  using assms by blast

lemma an_adverse_event_in_a_narrative_does_not_identify_which_prior_action_the_author_considers_its_moral_cause:
  fixes earlier later :: "'e"
    and responsibleForReportedPenalty :: "'e \<Rightarrow> bool"
  assumes "responsibleForReportedPenalty later"
      "\<not> responsibleForReportedPenalty earlier"
  shows "earlier \<noteq> later"
  using assms by auto

lemma the_argument_from_sinai_needs_a_premise_transferring_a_specific_old_law_precept_to_the_later_occasion:
  fixes oldOccasion newOccasion :: "'e"
    and abstentionRequired :: "'e \<Rightarrow> bool"
  assumes "abstentionRequired oldOccasion"
      "abstentionRequired oldOccasion \<longrightarrow> abstentionRequired newOccasion"
  shows "abstentionRequired newOccasion"
  using assms by blast

lemma a_circumstance_which_does_not_change_the_moral_species_cannot_alone_turn_the_venial_case_into_a_mortal_one_under_the_sources_criterion:
  fixes time :: "'e"
    and changesSpecies convertsVenialToMortal :: "'e \<Rightarrow> bool"
  assumes "\<not> changesSpecies time"
      "(\<forall> x. convertsVenialToMortal x \<longrightarrow> changesSpecies x)"
  shows "\<not> convertsVenialToMortal time"
  using assms by blast

lemma the_sequence_of_two_acts_does_not_require_treating_the_first_as_the_one_against_conscience:
  fixes earlier later :: "'e"
    and againstConscience :: "'e \<Rightarrow> bool"
  assumes "\<not> againstConscience earlier \<and> againstConscience later"
  shows "later \<noteq> earlier"
  using assms by auto

lemma a_precept_about_bodily_purity_in_the_older_law_can_evidence_fittingness_without_imposing_the_same_obligation_in_the_new:
  fixes observance :: "'e"
    and olderPrecept fitting laterPrecept :: "'e \<Rightarrow> bool"
  assumes "olderPrecept observance"
      "fitting observance \<and> \<not> laterPrecept observance"
  shows "(olderPrecept observance \<and> fitting observance) \<and> \<not> laterPrecept observance"
  using assms by blast

lemma a_principle_about_consent_to_anothers_fault_does_not_establish_that_every_response_approves_the_requesters_intention:
  fixes person :: "'e"
    and actuallyAssents sharesFault :: "'e \<Rightarrow> bool"
  assumes "actuallyAssents person"
      "(\<forall> x. actuallyAssents x \<longrightarrow> sharesFault x)"
  shows "sharesFault person"
  using assms by blast

lemma the_analogy_with_a_fixed_hour_of_service_requires_that_the_time_of_prayer_be_equally_irreplaceable:
  fixes prayer specialService :: "'e"
    and sameHourIndispensable :: "'e \<Rightarrow> bool"
  assumes "sameHourIndispensable specialService"
      "sameHourIndispensable specialService \<longrightarrow> sameHourIndispensable prayer"
  shows "sameHourIndispensable prayer"
  using assms by blast

lemma the_pauline_condition_for_a_joint_suspension_excludes_a_suspension_based_solely_on_the_date:
  fixes feast :: "'e"
    and jointlyAgreed suspensionAuthorized :: "'e \<Rightarrow> bool"
  assumes "\<not> jointlyAgreed feast"
      "(\<forall> x. suspensionAuthorized x \<longrightarrow> jointlyAgreed x)"
  shows "\<not> suspensionAuthorized feast"
  using assms by blast

lemma undergoing_an_act_unwillingly_is_insufficient_for_attributing_assent_to_anothers_purpose:
  fixes person :: "'e"
    and willing assentsToPurpose :: "'e \<Rightarrow> bool"
  assumes "\<not> willing person"
      "(\<forall> x. assentsToPurpose x \<longrightarrow> willing x)"
  shows "\<not> assentsToPurpose person"
  using assms by blast

lemma an_obligation_to_pray_during_a_period_can_be_satisfied_at_a_distinct_later_hour_on_the_assumed_rule_of_compensation:
  fixes firstHour laterHour :: "'e"
    and fulfillsPrayerObligation :: "'e \<Rightarrow> bool"
  assumes "firstHour \<noteq> laterHour"
      "fulfillsPrayerObligation laterHour"
  shows "(\<exists> t. t \<noteq> firstHour \<and> fulfillsPrayerObligation t)"
  using assms by auto

end
