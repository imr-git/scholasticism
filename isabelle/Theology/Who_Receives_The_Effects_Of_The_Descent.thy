theory Who_Receives_The_Effects_Of_The_Descent
  imports Where_The_Descent_Is_Predicated_And_When_It_Ends
begin

lemma absence_of_an_identified_benefit_is_weaker_than_the_absence_of_every_benefit:
  fixes release :: "'b"
    and identified conferred :: "'b \<Rightarrow> bool"
  assumes "\<not> identified release"
    "\<forall> b. conferred b \<longrightarrow> identified b"
  shows "\<not> conferred release"
  using assms by blast

lemma hope_and_exemption_from_sensory_pain_can_precede_actual_possession_of_glory:
  fixes before after :: "'t"
    and hopes enjoysVision suffersPain :: "'t \<Rightarrow> bool"
  assumes "hopes before"
    "\<not> suffersPain before"
    "\<not> enjoysVision before"
    "enjoysVision after"
  shows "(hopes before \<and> \<not> suffersPain before) \<and> (enjoysVision after \<and> before \<noteq> after)"
  using assms by metis

lemma prior_justification_would_exclude_detention_if_only_personal_fault_could_explain_it:
  fixes patriarch :: "'p"
    and personalFault detained :: "'p \<Rightarrow> bool"
  assumes "\<not> personalFault patriarch"
    "\<forall> p. detained p \<longrightarrow> personalFault p"
  shows "\<not> detained patriarch"
  using assms by blast

lemma personal_purification_of_the_fathers_can_precede_removal_of_the_inherited_barrier:
  fixes patriarch :: "'p"
    and faithful merits personallyClear commonBar enters :: "'p \<Rightarrow> bool"
  assumes "faithful patriarch"
    "\<forall> p. faithful p \<longrightarrow> merits p \<and> personallyClear p"
    "commonBar patriarch"
    "\<forall> p. enters p \<longrightarrow> \<not> commonBar p"
  shows "(merits patriarch \<and> personallyClear patriarch) \<and> \<not> enters patriarch"
  by (rule a_just_person_can_have_a_title_through_faith_while_a_common_barrier_still_prevents_entry[where patriarch=patriarch and faithful=faithful and merits=merits and personallyClear=personallyClear and commonBar=commonBar and enters=enters, OF assms(1-4)])

lemma a_prior_removal_of_the_sole_cause_of_detention_would_already_end_detention:
  fixes person :: "'p"
    and impeded detained :: "'p \<Rightarrow> bool"
  assumes "\<not> impeded person"
    "\<forall> p. detained p \<longrightarrow> impeded p"
  shows "\<not> detained person"
  using assms by blast

lemma immediate_illumination_at_descent_does_not_advance_the_time_of_local_departure:
  fixes entry later :: "'t"
    and enjoysGlory departed :: "'t \<Rightarrow> bool"
  assumes "enjoysGlory entry"
    "\<not> departed entry"
    "departed later"
  shows "(enjoysGlory entry \<and> \<not> departed entry) \<and> entry \<noteq> later"
  by (rule the_immediate_grant_of_glory_can_precede_a_later_local_departure[where entry=entry and later=later and enjoysGlory=enjoysGlory and departed=departed, OF assms(1-3)])

lemma the_passion_sermons_generalization_is_restricted_to_the_just_detained_under_the_inherited_bond:
  fixes father :: "'p"
    and just inheritedBond released :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. just p \<longrightarrow> inheritedBond p \<longrightarrow> released p"
    "just father \<and> inheritedBond father"
  shows "\<exists> p. just p \<and> released p"
  using assms by blast

lemma the_isaiah_visitation_implies_release_only_if_every_visitation_has_that_effect:
  fixes person :: "'p"
    and visited released :: "'p \<Rightarrow> bool"
  assumes "visited person"
    "\<forall> p. visited p \<longrightarrow> released p"
  shows "released person"
  using assms by blast

lemma visitation_can_have_different_consequences_for_differently_disposed_recipients:
  fixes person :: "'p"
    and visited judged released :: "'p \<Rightarrow> bool"
  assumes "visited person"
    "judged person"
    "\<forall> p. judged p \<longrightarrow> \<not> released p"
  shows "(visited person \<and> \<not> released person) \<and> \<not> (\<forall> p. visited p \<longrightarrow> released p)"
  using assms by blast

lemma the_unqualified_absence_of_every_mercy_would_locate_the_prisoners_only_under_the_objectors_defining_rule:
  fixes captives :: "'p"
    and noRefreshment damned :: "'p \<Rightarrow> bool"
  assumes "noRefreshment captives"
    "\<forall> p. noRefreshment p \<longrightarrow> damned p"
  shows "damned captives"
  using assms by blast

lemma lack_of_the_full_refreshment_of_release_does_not_exclude_other_mercies:
  fixes father :: "'p"
    and otherFavor perfectFreedom :: "'p \<Rightarrow> bool"
  assumes "otherFavor father"
    "\<not> perfectFreedom father"
  shows "\<not> (\<forall> p. \<not> perfectFreedom p \<longrightarrow> \<not> otherFavor p)"
  using assms by blast

lemma a_transfer_of_benefits_between_life_and_death_requires_comparable_recipient_states:
  fixes classOfPersons :: "'c"
    and releasedInLife releasedAfterDeath :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. releasedInLife c"
    "\<forall> c. releasedInLife c \<longrightarrow> releasedAfterDeath c"
  shows "releasedAfterDeath classOfPersons"
  using assms by blast

lemma an_unchanged_agent_can_meet_a_recipient_with_a_changed_capacity_for_conversion:
  fixes life after :: "'t"
    and powerActive canConvert :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. powerActive t"
    "canConvert life"
    "\<not> canConvert after"
  shows "((powerActive life \<and> canConvert life) \<and> powerActive after) \<and> \<not> (\<forall> t. powerActive t \<longrightarrow> canConvert t)"
  using assms by blast

lemma the_qualification_in_the_gloss_on_hosea_distinguishes_those_brought_out_from_those_left:
  fixes below reprobate released :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. reprobate p \<longrightarrow> \<not> released p"
    "\<forall> p. below p \<longrightarrow> reprobate p"
  shows "\<forall> p. below p \<longrightarrow> \<not> released p"
  using assms by blast

lemma a_shared_inherited_barrier_would_entail_the_same_outcome_if_it_exhausted_every_condition:
  fixes father child :: "'p"
    and sharesBar released :: "'p \<Rightarrow> bool"
  assumes "sharesBar father \<and> released father"
    "sharesBar child"
    "\<forall> a b. sharesBar a \<longrightarrow> sharesBar b \<longrightarrow> released a \<longrightarrow> released b"
  shows "released child"
  using assms by blast

lemma the_fathers_and_children_are_assigned_different_capacities_in_the_articles_historical_premises:
  fixes father child :: "'p"
    and sharesBar purified capable :: "'p \<Rightarrow> bool"
  assumes "sharesBar father \<and> sharesBar child"
    "purified father"
    "\<forall> p. purified p \<longrightarrow> capable p"
    "\<not> capable child"
  shows "(sharesBar father \<and> capable father) \<and> \<not> (\<forall> p. sharesBar p \<longrightarrow> capable p)"
  using assms by blast

lemma an_inclusive_reading_of_the_many_in_romans_would_extend_the_result_to_every_one_in_the_first_group:
  fixes child :: "'p"
    and inAdam sharesGrace :: "'p \<Rightarrow> bool"
  assumes "inAdam child"
    "\<forall> p. inAdam p \<longrightarrow> sharesGrace p"
  shows "sharesGrace child"
  using assms by blast

lemma a_claim_about_many_in_each_group_does_not_identify_members_of_the_two_groups:
  fixes one other :: "'p"
    and inAdam regenerated :: "'p \<Rightarrow> bool"
  assumes "inAdam one"
    "regenerated other"
    "\<not> regenerated one"
  shows "((\<exists> p. inAdam p) \<and> (\<exists> p. regenerated p)) \<and> \<not> (\<forall> p. inAdam p \<longrightarrow> regenerated p)"
  using assms by blast

lemma a_common_source_for_two_applications_would_imply_identical_beneficiaries_only_with_a_transfer_rule:
  fixes child :: "'p"
    and baptism descent :: "'m"
    and sameSource :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
    and benefits :: "'m \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "sameSource baptism descent"
    "benefits baptism child"
    "\<forall> a b p. sameSource a b \<longrightarrow> benefits a p \<longrightarrow> benefits b p"
  shows "benefits descent child"
  using assms by blast

lemma different_times_for_baptism_and_descent_do_not_share_the_same_premise_about_transition_to_grace:
  fixes life after :: "'t"
    and transition occurs :: "'t \<Rightarrow> bool"
  assumes "transition life"
    "\<not> transition after"
    "\<forall> t. occurs t \<longrightarrow> transition t"
  shows "transition life \<and> \<not> occurs after"
  using assms by blast

lemma romans_three_requires_an_additional_premise_about_the_childs_participation_for_the_medieval_conclusion:
  fixes child :: "'p"
    and participates receives :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. receives p \<longrightarrow> participates p"
    "\<not> participates child"
  shows "\<not> receives child"
  using assms by blast

lemma augustines_assertion_that_some_sufferers_benefited_does_not_settle_whether_all_were_released:
  fixes person :: "'p"
    and purged condemned released :: "'p \<Rightarrow> bool"
  assumes "purged person \<or> condemned person"
    "released person"
    "\<forall> p. condemned p \<longrightarrow> \<not> released p"
  shows "\<exists> p. purged p \<and> released p"
  using assms by blast

lemma a_benefit_conferred_on_some_of_those_undergoing_purification_does_not_establish_universal_release:
  fixes one other :: "'p"
    and ready released :: "'p \<Rightarrow> bool"
  assumes "ready one"
    "\<forall> p. ready p \<longrightarrow> released p"
    "\<not> ready other"
    "\<forall> p. released p \<longrightarrow> ready p"
  shows "(\<exists> p. released p) \<and> \<not> (\<forall> p. released p)"
  using assms by blast

lemma a_uniform_order_of_efficacy_would_transfer_the_eucharistic_benefit_to_the_descent:
  fixes soul :: "'p"
    and eucharisticBenefit releasedByDescent :: "'p \<Rightarrow> bool"
  assumes "eucharisticBenefit soul"
    "\<forall> p. eucharisticBenefit p \<longrightarrow> releasedByDescent p"
  shows "releasedByDescent soul"
  using assms by blast

lemma the_general_satisfaction_and_its_special_application_do_not_make_the_descent_a_second_satisfaction:
  fixes one other :: "'p"
    and available applies released :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. available p"
    "applies one"
    "\<not> applies other"
    "\<forall> p. available p \<longrightarrow> applies p \<longrightarrow> released p"
    "\<forall> p. released p \<longrightarrow> applies p"
  shows "(released one \<and> available other) \<and> \<not> released other"
  by (rule one_common_origin_can_supply_each_sacramental_application_without_every_person_having_already_received_it[where one=one and other=other and available=available and applied=applies and pardoned=released, OF assms(1-5)])

lemma the_healing_of_a_whole_person_transfers_to_both_penalties_only_with_a_uniform_scope_assumption:
  fixes common personal :: "'f"
    and affected remedied :: "'f \<Rightarrow> bool"
  assumes "affected common \<and> affected personal"
    "remedied common"
    "\<forall> a b. affected a \<longrightarrow> affected b \<longrightarrow> remedied a \<longrightarrow> remedied b"
  shows "remedied personal"
  using assms by blast

lemma the_common_and_the_personal_impediments_can_be_removed_in_opposite_orders_in_different_people:
  fixes father soul :: "'p"
    and personalClear commonClear :: "'p \<Rightarrow> bool"
  assumes "personalClear father \<and> \<not> commonClear father"
    "commonClear soul \<and> \<not> personalClear soul"
  shows "\<not> (\<forall> p. personalClear p \<longrightarrow> commonClear p) \<and> \<not> (\<forall> p. commonClear p \<longrightarrow> personalClear p)"
  using assms by blast

lemma gregorys_claim_about_the_place_no_longer_entered_excludes_identifying_it_without_qualification_with_purgatory:
  fixes emptied purgatory :: "'l"
    and stillEntered :: "'l \<Rightarrow> bool"
  assumes "\<not> stillEntered emptied"
    "stillEntered purgatory"
  shows "emptied \<noteq> purgatory"
  using assms by metis

end
