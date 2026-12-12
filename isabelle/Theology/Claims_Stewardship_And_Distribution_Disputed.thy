theory Claims_Stewardship_And_Distribution_Disputed
  imports Gifts_Proportion_And_Provision_Disputed
begin

lemma using_lukes_mammon_of_inequity_as_permission_to_give_stolen_goods_requires_a_particular_reading_of_the_phrase:
  fixes unjustlyAcquired namedMammon mayGive :: "'g \<Rightarrow> bool"
    and wealth :: "'g"
  assumes "unjustlyAcquired wealth"
    "\<forall> g. unjustlyAcquired g \<longrightarrow> namedMammon g"
    "\<forall> g. namedMammon g \<longrightarrow> mayGive g"
  shows "\<exists> g. unjustlyAcquired g \<and> mayGive g"
  using assms by blast

lemma the_objection_treats_every_shameful_source_of_income_as_an_injustice_of_acquisition:
  fixes shamefulSource unjustTitle mayGive :: "'g \<Rightarrow> bool"
    and payment :: "'g"
  assumes "shamefulSource payment"
    "\<forall> g. shamefulSource g \<longrightarrow> unjustTitle g"
    "mayGive payment"
  shows "\<exists> g. unjustTitle g \<and> mayGive g"
  using assms by blast

lemma ambroses_case_of_urgent_subsistence_questions_an_unrestricted_priority_of_retention:
  fixes inExtremeNeed lacksOtherHelp aidOwed :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "inExtremeNeed person"
    "lacksOtherHelp person"
    "\<forall> p. inExtremeNeed p \<longrightarrow> lacksOtherHelp p \<longrightarrow> aidOwed p"
  shows "aidOwed person"
  using assms by blast

lemma a_gift_from_goods_due_back_to_the_injured_person_cannot_be_justified_as_the_givers_own_alms:
  fixes owed disposable ownAlms :: "'g \<Rightarrow> bool"
    and goods :: "'g"
  assumes "owed goods"
    "\<forall> g. owed g \<longrightarrow> \<not> disposable g"
    "\<forall> g. ownAlms g \<longrightarrow> disposable g"
  shows "\<not> ownAlms goods"
  using assms by (rule a_prior_claim_of_restitution_excludes_disposal_as_ones_own_alms)

lemma augustines_reading_of_mammon_permits_the_name_to_apply_to_wealth_without_a_defect_in_the_current_title:
  fixes unequallyDistributed namedMammon unjustTitle :: "'g \<Rightarrow> bool"
    and goods :: "'g"
  assumes "unequallyDistributed goods"
    "\<forall> g. unequallyDistributed g \<longrightarrow> namedMammon g"
    "\<not> unjustTitle goods"
  shows "\<not> (\<forall> g. namedMammon g \<longrightarrow> unjustTitle g)"
  using assms by blast

lemma a_gaming_receipt_subject_to_restitution_cannot_be_disposed_of_as_the_winners_own_alms:
  fixes fraudulent owed disposable ownAlms :: "'g \<Rightarrow> bool"
    and stake :: "'g"
  assumes "fraudulent stake"
    "\<forall> g. fraudulent g \<longrightarrow> owed g"
    "\<forall> g. owed g \<longrightarrow> \<not> disposable g"
    "\<forall> g. ownAlms g \<longrightarrow> disposable g"
  shows "\<not> ownAlms stake"
proof (rule a_prior_claim_of_restitution_excludes_disposal_as_ones_own_alms[where owedInRestitution=owed and disposableAsOwn=disposable])
  show "owed stake" using assms(1,2) by blast
  show "\<forall>g. owed g \<longrightarrow> \<not> disposable g" using assms(3) .
  show "\<forall>g. ownAlms g \<longrightarrow> disposable g" using assms(4) .
qed

lemma where_consent_can_be_sought_without_exposing_the_person_in_need_to_danger_the_reply_requires_consulting_the_owner:
  fixes subsistenceEmergency consentReachableWithoutDanger shouldConsultOwner :: "'s \<Rightarrow> bool"
    and caseAtHand :: "'s"
  assumes "subsistenceEmergency caseAtHand"
    "consentReachableWithoutDanger caseAtHand"
    "\<forall> s. subsistenceEmergency s \<longrightarrow> consentReachableWithoutDanger s \<longrightarrow> shouldConsultOwner s"
  shows "shouldConsultOwner caseAtHand"
  using assms by blast

lemma the_objection_from_religious_vocation_assumes_that_piety_requires_personal_disposal_of_monastic_property:
  fixes professed canPracticePiety mayDispose :: "'p \<Rightarrow> bool"
    and religious :: "'p"
  assumes "professed religious"
    "\<forall> p. professed p \<longrightarrow> canPracticePiety p"
    "\<forall> p. canPracticePiety p \<longrightarrow> mayDispose p"
  shows "mayDispose religious"
  using assms by blast

lemma lucys_gift_challenges_a_blanket_prohibition_only_if_her_relation_falls_under_its_condition:
  fixes withinClaimedRestriction givesWithoutPartnersConsent :: "'p \<Rightarrow> bool"
    and lucy :: "'p"
  assumes "withinClaimedRestriction lucy"
    "givesWithoutPartnersConsent lucy"
  shows "\<not> (\<forall> p. withinClaimedRestriction p \<longrightarrow> \<not> givesWithoutPartnersConsent p)"
  using assms by blast

lemma a_childs_permission_to_use_a_good_for_bodily_support_does_not_itself_supply_permission_to_give_it:
  fixes mayUse mayGive :: "'g \<Rightarrow> bool"
    and familyGoods :: "'g"
  assumes "mayUse familyGoods"
    "\<forall> g. mayUse g \<longrightarrow> mayGive g"
  shows "mayGive familyGoods"
  using assms by blast

lemma the_servants_permission_to_act_for_the_householders_advantage_gives_the_objections_conclusion_if_the_act_counts_as_entrusted:
  fixes benefitsHouseholder withinCommission permitted :: "'a \<Rightarrow> bool"
    and gift :: "'a"
  assumes "benefitsHouseholder gift"
    "\<forall> a. benefitsHouseholder a \<longrightarrow> withinCommission a"
    "\<forall> a. withinCommission a \<longrightarrow> permitted a"
  shows "permitted gift"
  using assms by blast

lemma augustines_restriction_to_ones_own_goods_applies_when_an_uncommissioned_disposition_would_be_of_anothers_property:
  fixes belongsToAnother uncommissioned mayGiveAsOwn :: "'g \<Rightarrow> bool"
    and goods :: "'g"
  assumes "belongsToAnother goods"
    "uncommissioned goods"
    "\<forall> g. belongsToAnother g \<longrightarrow> uncommissioned g \<longrightarrow> \<not> mayGiveAsOwn g"
  shows "\<not> mayGiveAsOwn goods"
  using assms by blast

lemma an_abbots_commission_permits_a_monastic_steward_to_distribute_goods_within_the_scope_of_the_commission:
  fixes commissionedFor mayDistribute :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and steward :: "'p"
    and goods :: "'g"
  assumes "commissionedFor steward goods"
    "\<forall> p g. commissionedFor p g \<longrightarrow> mayDistribute p g"
  shows "\<exists> g. commissionedFor steward g \<and> mayDistribute steward g"
  using assms by blast

lemma property_reserved_to_household_maintenance_and_disposable_personal_goods_can_have_different_conditions:
  fixes entrusted freelyDisposable mayGive :: "'g \<Rightarrow> bool"
    and household personal :: "'g"
  assumes "entrusted household"
    "freelyDisposable personal"
    "\<forall> g. freelyDisposable g \<longrightarrow> mayGive g"
    "\<forall> g. entrusted g \<longrightarrow> \<not> freelyDisposable g"
  shows "household \<noteq> personal \<and> mayGive personal"
  using assms by (rule authority_over_some_goods_need_not_extend_to_every_good)

lemma a_small_gift_with_reasonably_presumed_assent_can_be_distinguished_from_the_general_administration_of_a_household:
  fixes small presumedAssent permission :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "small gift"
    "presumedAssent gift"
    "\<forall> g. small g \<longrightarrow> presumedAssent g \<longrightarrow> permission g"
  shows "permission gift"
  using assms by blast

lemma the_collective_reply_extends_the_condition_of_commission_or_permission_to_a_household_servant:
  fixes commissioned permitted otherGoods :: "'g \<Rightarrow> bool"
    and one other :: "'g"
  assumes "commissioned one"
    "\<forall> g. commissioned g \<longrightarrow> permitted g"
    "otherGoods other \<and> \<not> permitted other"
  shows "permitted one \<and> \<not> (\<forall> g. otherGoods g \<longrightarrow> permitted g)"
  using assms by blast

lemma the_objection_from_a_relative_who_does_wrong_takes_sirach_as_an_exclusion_of_the_person_under_every_description:
  fixes relative contraryToGood owedPriority :: "'p \<Rightarrow> bool"
    and kin :: "'p"
  assumes "relative kin"
    "contraryToGood kin"
    "\<forall> p. contraryToGood p \<longrightarrow> \<not> owedPriority p"
  shows "\<not> (\<forall> p. relative p \<longrightarrow> owedPriority p)"
  using assms by blast

lemma the_argument_for_a_saintly_recipient_treats_the_recipients_intercession_as_the_single_measure:
  fixes greaterIntercession higherPriority :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and saint relative :: "'p"
  assumes "greaterIntercession saint relative"
    "\<forall> x y. greaterIntercession x y \<longrightarrow> higherPriority x y"
  shows "higherPriority saint relative"
  using assms by blast

lemma including_the_giver_as_a_possible_recipient_of_their_own_alms_would_make_self_nearness_a_counterexample:
  fixes nearestToSelf canGiveSelfAlms :: "'p \<Rightarrow> bool"
    and giver :: "'p"
  assumes "nearestToSelf giver"
    "\<not> canGiveSelfAlms giver"
  shows "\<not> (\<forall> p. nearestToSelf p \<longrightarrow> canGiveSelfAlms p)"
  using assms by blast

lemma first_timothys_obligation_toward_members_of_ones_household_gives_an_instance_of_a_special_duty:
  fixes dependent owedSpecialCare :: "'p \<Rightarrow> bool"
    and relative :: "'p"
  assumes "dependent relative"
    "\<forall> p. dependent p \<longrightarrow> owedSpecialCare p"
  shows "\<exists> p. dependent p \<and> owedSpecialCare p"
  using assms by blast

lemma helping_a_relative_sustain_life_is_distinct_from_furthering_a_fault:
  fixes supportsNature fostersFault fittingHelp :: "'a \<Rightarrow> bool"
    and food inducement :: "'a"
  assumes "supportsNature food"
    "fostersFault inducement"
    "\<forall> a. supportsNature a \<longrightarrow> fittingHelp a"
    "\<forall> a. fostersFault a \<longrightarrow> \<not> fittingHelp a"
  shows "fittingHelp food \<and> \<not> fittingHelp inducement"
  using assms by (rule preserving_a_persons_nature_and_fostering_a_fault_present_different_objects_for_assistance)

lemma the_merit_of_charitable_order_and_the_benefit_of_a_recipients_prayer_are_distinct_grounds:
  fixes observesOrder :: "'g \<Rightarrow> bool"
    and receivedBy praysForDonor :: "'g \<Rightarrow> 'p \<Rightarrow> bool"
    and recipient :: "'p"
    and gift :: "'g"
  assumes "observesOrder gift"
    "receivedBy gift recipient"
    "\<forall> g p. receivedBy g p \<longrightarrow> praysForDonor g p"
  shows "observesOrder gift \<and> praysForDonor gift recipient"
  using assms by blast

lemma a_needy_administrator_can_be_a_recipient_of_anothers_distribution_on_the_same_terms_as_others:
  fixes eligible authorizedToReceive administrator :: "'p \<Rightarrow> bool"
    and steward :: "'p"
  assumes "administrator steward"
    "eligible steward"
    "\<forall> p. eligible p \<longrightarrow> authorizedToReceive p"
  shows "administrator steward \<and> authorizedToReceive steward"
  using assms by blast

lemma the_objection_from_ambrose_construes_abundance_as_a_gift_that_exceeds_what_the_recipient_needs:
  fixes abundant enrichesBeyondNeed advisable :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "abundant gift"
    "\<forall> g. abundant g \<longrightarrow> enrichesBeyondNeed g"
    "\<forall> g. enrichesBeyondNeed g \<longrightarrow> \<not> advisable g"
  shows "\<not> advisable gift"
  using assms by blast

lemma ambroses_caution_against_pouring_out_resources_applies_to_abundance_only_under_the_objections_classification:
  fixes abundant indiscriminateExhaustion prudent :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "abundant gift"
    "\<forall> g. abundant g \<longrightarrow> indiscriminateExhaustion g"
    "\<forall> g. indiscriminateExhaustion g \<longrightarrow> \<not> prudent g"
  shows "\<not> prudent gift"
  using assms by blast

lemma the_objection_from_second_corinthians_assumes_an_abundant_gift_would_put_the_giver_in_distress_for_anothers_ease:
  fixes abundant givesEaseAtDonorsExpense advisable :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "abundant gift"
    "\<forall> g. abundant g \<longrightarrow> givesEaseAtDonorsExpense g"
    "\<forall> g. givesEaseAtDonorsExpense g \<longrightarrow> \<not> advisable g"
  shows "\<not> advisable gift"
  using assms by blast

lemma tobits_counsel_to_give_abundantly_is_conditioned_on_having_abundant_resources:
  fixes hasMuch shouldGiveAbundantly :: "'p \<Rightarrow> bool"
    and donor :: "'p"
  assumes "hasMuch donor"
    "\<forall> p. hasMuch p \<longrightarrow> shouldGiveAbundantly p"
  shows "shouldGiveAbundantly donor"
  using assms by blast

lemma with_two_needy_households_one_can_preserve_total_giving_and_end_the_superfluity_of_a_single_allocation:
  fixes needA needB :: nat
  assumes need: "0 < needB"
  shows "\<exists>shared concentrated. alms_total shared = alms_total concentrated \<and>
    meets_both needA needB shared \<and> \<not> meets_both needA needB concentrated"
proof -
  have distribution: "alms_total \<lparr>first_portion=needA, second_portion=needB\<rparr> =
            alms_total \<lparr>first_portion=needA+needB, second_portion=0\<rparr> \<and>
          meets_both needA needB \<lparr>first_portion=needA, second_portion=needB\<rparr> \<and>
          \<not> meets_both needA needB \<lparr>first_portion=needA+needB, second_portion=0\<rparr>"
    using need by (rule sharing_after_sufficiency_can_relieve_a_second_need[unfolded Let_def])
  from distribution show ?thesis by blast
qed

lemma a_change_of_station_can_make_a_comprehensive_gift_different_from_exhausting_resources_under_continuing_obligations:
  fixes changesStation hasContinuingPriorObligations givesAll :: "'p \<Rightarrow> bool"
    and elisha :: "'p"
  assumes "changesStation elisha"
    "givesAll elisha"
    "\<forall> p. changesStation p \<longrightarrow> \<not> hasContinuingPriorObligations p"
  shows "\<exists> p. givesAll p \<and> \<not> hasContinuingPriorObligations p"
  using assms by blast

lemma moderation_on_the_recipient_side_and_subsistence_on_the_donor_side_are_two_conditions_of_pauls_comparison:
  fixes meetsAssessedNeed leavesSubsistence recipientFitting donorFitting :: "'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "meetsAssessedNeed gift"
    "leavesSubsistence gift"
    "\<forall> g. meetsAssessedNeed g \<longrightarrow> recipientFitting g"
    "\<forall> g. leavesSubsistence g \<longrightarrow> donorFitting g"
  shows "recipientFitting gift \<and> donorFitting gift"
  using assms by blast

end
