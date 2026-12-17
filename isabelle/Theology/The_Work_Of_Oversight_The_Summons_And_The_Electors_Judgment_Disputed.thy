theory The_Work_Of_Oversight_The_Summons_And_The_Electors_Judgment_Disputed
  imports Lombard_Grades_Of_Ministry_And_Simony_Arguments Episcopal_Office The_Pastoral_Promise_The_Parish_And_The_Comparison_Of_Offices_Disputed
begin

lemma pauls_good_work_in_first_timothy_can_be_desired_without_desiring_every_advantage_of_the_office:
  fixes wantsWork wantsRank wantsAll :: "'p \<Rightarrow> bool"
    and candidate :: "'p"
  assumes "wantsWork candidate"
    "\<not> wantsRank candidate"
    "\<forall> p. wantsAll p \<longrightarrow> wantsRank p"
  shows "\<exists> p. wantsWork p \<and> \<not> wantsAll p"
  by (rule desiring_pastoral_service_and_desiring_its_honor_have_different_objects[where wantsService=wantsWork and wantsRank=wantsRank and wantsEveryAccompaniment=wantsAll and candidate=candidate, OF assms])

lemma augustines_reading_of_the_name_of_oversight_locates_pauls_praise_in_the_work_itself:
  fixes bishop person :: "'p"
    and entrusted owes watchesConduct watchesLife fulfills :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and wantsRank :: "'p \<Rightarrow> bool"
  assumes "entrusted bishop person"
    "\<forall> b p. entrusted b p \<longrightarrow> owes b p"
    "\<forall> b p. owes b p \<longrightarrow> (fulfills b p \<longleftrightarrow> watchesConduct b p \<and> watchesLife b p)"
    "wantsRank bishop"
    "\<not> watchesLife bishop person"
  shows "owes bishop person \<and> wantsRank bishop \<and> \<not> fulfills bishop person"
proof -
  have oversight: "owes bishop person \<and> (fulfills bishop person \<longleftrightarrow> watchesConduct bishop person \<and> watchesLife bishop person) \<and>
      (\<not>watchesConduct bishop person \<or> \<not>watchesLife bishop person \<longrightarrow> \<not>fulfills bishop person)"
    by (rule the_work_of_episcopal_oversight_concerns_the_conduct_and_life_of_people_entrusted_to_the_bishop[where overseer=bishop and person=person and entrusted=entrusted and owesOversight=owes and watchesConduct=watchesConduct and watchesLife=watchesLife and fulfills=fulfills, OF assms(1-3)])
  from oversight assms(4,5) show ?thesis by blast
qed

lemma a_higher_office_can_require_the_maturity_that_a_lower_state_is_meant_to_develop:
  fixes mayLearn fitToGovern mature :: "'p \<Rightarrow> bool"
    and beginner :: "'p"
  assumes "mayLearn beginner \<and> \<not> mature beginner"
    "\<forall> p. fitToGovern p \<longrightarrow> mature p"
  shows "mayLearn beginner \<and> \<not> fitToGovern beginner"
  using assms by blast

lemma the_invitation_to_become_perfect_differs_from_the_prerequisite_of_teaching_another:
  fixes mayLearn fitToGovern mature :: "'p \<Rightarrow> bool"
    and beginner :: "'p"
  assumes "mayLearn beginner \<and> \<not> mature beginner"
    "\<forall> p. fitToGovern p \<longrightarrow> mature p"
  shows "mayLearn beginner \<and> \<not> fitToGovern beginner"
  by (rule a_higher_office_can_require_the_maturity_that_a_lower_state_is_meant_to_develop[where mayLearn=mayLearn and fitToGovern=fitToGovern and mature=mature and beginner=beginner, OF assms])

lemma the_proverbs_image_of_withheld_grain_needs_an_assigned_responsibility_for_distribution:
  fixes capable charged neglect :: "'p \<Rightarrow> bool"
    and scholar :: "'p"
  assumes "capable scholar \<and> \<not> charged scholar"
    "\<forall> p. neglect p \<longrightarrow> charged p"
  shows "capable scholar \<and> \<not> neglect scholar"
  using assms by blast

lemma a_person_able_to_teach_is_not_on_that_account_alone_guilty_of_withholding_the_entrusted_work:
  fixes capable charged neglect :: "'p \<Rightarrow> bool"
    and scholar :: "'p"
  assumes "capable scholar \<and> \<not> charged scholar"
    "\<forall> p. neglect p \<longrightarrow> charged p"
  shows "capable scholar \<and> \<not> neglect scholar"
  by (rule the_proverbs_image_of_withheld_grain_needs_an_assigned_responsibility_for_distribution[where capable=capable and charged=charged and neglect=neglect and scholar=scholar, OF assms])

lemma isaiahs_particular_call_does_not_make_every_instance_of_self_nomination_an_equivalent_case:
  fixes attested analogous :: "'p \<Rightarrow> bool"
    and isaiah candidate :: "'p"
  assumes "attested isaiah"
    "\<not> attested candidate"
    "\<forall> p. analogous p \<longrightarrow> attested p"
  shows "isaiah \<noteq> candidate \<and> \<not> analogous candidate"
  using assms by metis

lemma the_cleansing_gregory_reads_in_isaiah_is_a_condition_of_the_analogy_to_a_candidate:
  fixes attested analogous :: "'p \<Rightarrow> bool"
    and isaiah candidate :: "'p"
  assumes "attested isaiah"
    "\<not> attested candidate"
    "\<forall> p. analogous p \<longrightarrow> attested p"
  shows "isaiah \<noteq> candidate \<and> \<not> analogous candidate"
  by (rule isaiahs_particular_call_does_not_make_every_instance_of_self_nomination_an_equivalent_case[where attested=attested and analogous=analogous and isaiah=isaiah and candidate=candidate, OF assms])

lemma augustines_distinction_between_holding_office_well_and_seeking_precedence_requires_two_assessments:
  fixes justWork rankSeeking praised :: "'a \<Rightarrow> bool"
    and service ambition :: "'a"
  assumes "justWork service"
    "rankSeeking ambition"
    "\<forall> a. justWork a \<longrightarrow> praised a"
    "\<forall> a. rankSeeking a \<longrightarrow> \<not> praised a"
  shows "praised service \<and> \<not> praised ambition \<and> service \<noteq> ambition"
  using assms by metis

lemma the_priority_of_contemplation_in_itself_does_not_establish_a_right_to_refuse_every_call_to_pastoral_service:
  fixes higher :: "'l \<Rightarrow> 'l \<Rightarrow> bool"
    and preferIn :: "'c \<Rightarrow> 'l \<Rightarrow> 'l \<Rightarrow> bool"
    and contemplation care :: "'l"
    and needOfChurch :: "'c"
  assumes "higher contemplation care"
    "preferIn needOfChurch care contemplation"
    "\<forall> c a d. preferIn c a d \<longrightarrow> \<not> preferIn c d a"
  shows "higher contemplation care \<and> \<not> (\<forall> c. preferIn c contemplation care)"
  by (rule a_transfer_to_urgent_ministry_can_reverse_the_practical_choice_even_if_contemplation_has_priority_in_itself[where higher=higher and preferIn=preferIn and contemplation=contemplation and ministry=care and urgent=needOfChurch, OF assms])

lemma accepting_an_imposed_pastoral_need_can_add_the_care_of_others_while_preserving_contemplation:
  fixes before after :: "'a \<Rightarrow> bool"
    and contemplation ministry :: "'a"
  assumes "before contemplation \<and> \<not> before ministry"
    "\<forall> a. before a \<longrightarrow> after a"
    "after ministry"
  shows "after contemplation \<and> after ministry \<and> \<not> (\<forall> a. after a \<longrightarrow> before a)"
  by (rule augustines_imposed_burden_adds_a_ministry_to_a_life_that_retains_time_for_truth[where before=before and after=after and contemplation=contemplation and office=ministry, OF assms])

lemma certainty_of_a_disqualifying_fault_and_merely_doubting_ones_fitness_are_different_grounds_for_refusing:
  fixes doubts knownBar refusalOnBar :: "'p \<Rightarrow> bool"
    and candidate :: "'p"
  assumes "doubts candidate \<and> \<not> knownBar candidate"
    "\<forall> p. refusalOnBar p \<longrightarrow> knownBar p"
  shows "doubts candidate \<and> \<not> refusalOnBar candidate"
  using assms by blast

lemma a_command_cannot_oblige_acceptance_while_an_impediment_outside_the_authoritys_power_to_remove_still_makes_it_unlawful:
  fixes dispensed blocks lawful owed :: "'c \<Rightarrow> bool"
    and fixedCase clearedCase :: "'c"
  assumes "blocks fixedCase \<and> \<not> dispensed fixedCase"
    "dispensed clearedCase"
    "\<forall> c. blocks c \<longrightarrow> \<not> dispensed c \<longrightarrow> \<not> lawful c"
    "\<forall> c. owed c \<longrightarrow> lawful c"
  shows "\<not> owed fixedCase \<and> fixedCase \<noteq> clearedCase"
  using assms by metis

lemma an_exemplary_report_of_declining_an_office_cannot_by_itself_authorize_every_promise_of_absolute_refusal:
  fixes declined absolutelyPermitted :: "'p \<Rightarrow> bool"
    and reported otherCase :: "'p"
  assumes "declined reported"
    "declined otherCase \<and> \<not> absolutelyPermitted otherCase"
  shows "(\<exists> p. declined p) \<and> \<not> (\<forall> p. declined p \<longrightarrow> absolutelyPermitted p)"
  using assms by blast

lemma a_vow_against_seeking_rank_can_reserve_the_case_of_an_obligation_imposed_by_a_superior:
  fixes summoned refusing observes :: "'c \<Rightarrow> bool"
    and necessary voluntary :: "'c"
  assumes "summoned necessary"
    "\<forall> c. summoned c \<longrightarrow> observes c \<longrightarrow> \<not> refusing c"
    "observes necessary \<and> refusing voluntary"
  shows "\<not> refusing necessary \<and> refusing voluntary \<and> necessary \<noteq> voluntary"
  using assms by metis

lemma augustines_letter_to_eudoxius_can_require_acceptance_of_a_public_need_without_commending_the_desire_for_elevation:
  fixes summoned useful duty ambitious :: "'p \<Rightarrow> bool"
    and candidate :: "'p"
  assumes "summoned candidate"
    "useful candidate"
    "\<not> ambitious candidate"
    "\<forall> p. summoned p \<longrightarrow> useful p \<longrightarrow> duty p"
  shows "duty candidate \<and> \<not> ambitious candidate"
  by (rule a_duty_to_accept_can_arise_from_anothers_authorized_command[where summoned=summoned and beneficial=useful and oughtToAccept=duty and selfSeeking=ambitious and candidate=candidate, OF assms])

lemma peters_answer_to_christ_can_attest_his_love_without_ascribing_a_comparative_rank_to_himself:
  fixes loves :: "'p \<Rightarrow> bool"
    and greater :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and peter other :: "'p"
  assumes "loves peter"
    "\<not> greater peter other"
  shows "loves peter \<and> \<not> (\<forall> p. greater peter p)"
  using assms by blast

lemma the_weight_given_to_love_in_peters_case_presupposes_the_other_fitness_known_to_christ:
  fixes fitToGovern eminent eligible :: "'p \<Rightarrow> bool"
    and peter other :: "'p"
  assumes "fitToGovern peter \<and> eminent peter"
    "eminent other \<and> \<not> fitToGovern other"
    "\<forall> p. eligible p \<longleftrightarrow> fitToGovern p \<and> eminent p"
  shows "eligible peter \<and> \<not> eligible other"
  using assms by blast

lemma symmachuss_demand_that_the_holder_excel_does_not_require_preexisting_superiority_at_every_earlier_time:
  fixes obligated excels :: "'t \<Rightarrow> bool"
    and election earlier :: "'t"
  assumes "obligated election"
    "\<not> excels earlier"
    "election \<noteq> earlier"
  shows "obligated election \<and> \<not> (\<forall> t u. obligated t \<longrightarrow> t \<noteq> u \<longrightarrow> excels u)"
  using assms by blast

lemma the_work_expected_of_the_bishop_after_election_need_not_be_a_ranking_of_all_candidates_before_election:
  fixes obligated excels :: "'t \<Rightarrow> bool"
    and election earlier :: "'t"
  assumes "obligated election"
    "\<not> excels earlier"
    "election \<noteq> earlier"
  shows "obligated election \<and> \<not> (\<forall> t u. obligated t \<longrightarrow> t \<noteq> u \<longrightarrow> excels u)"
  by (rule symmachuss_demand_that_the_holder_excel_does_not_require_preexisting_superiority_at_every_earlier_time[where obligated=obligated and excels=excels and election=election and earlier=earlier, OF assms])

lemma the_hierarchy_of_natural_agents_does_not_impose_a_single_order_on_pastoral_gifts_and_personal_holiness:
  fixes holier fitter :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "holier first second"
    "fitter second first"
    "\<forall> p q. fitter p q \<longrightarrow> \<not> fitter q p"
  shows "\<not> (\<forall> p q. holier p q \<longrightarrow> fitter p q)"
  by (rule fitness_for_a_particular_church_need_not_follow_the_order_of_absolute_holiness[where holier=holier and betterForChurch=fitter and first=first and second=second, OF assms])

lemma the_diversity_of_ministries_allows_the_person_better_suited_to_this_church_to_differ_from_the_holier_person:
  fixes holier fitter :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and first second :: "'p"
  assumes "holier first second"
    "fitter second first"
    "\<forall> p q. fitter p q \<longrightarrow> \<not> fitter q p"
  shows "\<not> (\<forall> p q. holier p q \<longrightarrow> fitter p q)"
  by (rule the_hierarchy_of_natural_agents_does_not_impose_a_single_order_on_pastoral_gifts_and_personal_holiness[where holier=holier and fitter=fitter and first=first and second=second, OF assms])

lemma the_decretals_permission_to_choose_a_good_person_does_not_relieve_the_elector_of_considering_the_churchs_good:
  fixes good fit eligible spirituallyBetter :: "'p \<Rightarrow> bool"
    and candidate other :: "'p"
  assumes "good candidate \<and> fit candidate"
    "spirituallyBetter other"
    "\<forall> p. good p \<longrightarrow> fit p \<longrightarrow> eligible p"
  shows "eligible candidate \<and> spirituallyBetter other"
  using assms by blast

lemma lukes_plow_image_applies_to_the_pastor_who_wants_to_abandon_a_charge_that_still_binds:
  fixes wishesQuiet bound mayLeave :: "'p \<Rightarrow> bool"
    and pastor :: "'p"
  assumes "wishesQuiet pastor"
    "bound pastor"
    "\<forall> p. mayLeave p \<longrightarrow> \<not> bound p"
  shows "\<exists> p. wishesQuiet p \<and> \<not> mayLeave p"
  by (rule desire_for_contemplative_quiet_does_not_cancel_a_binding_pastoral_charge[where wishesQuiet=wishesQuiet and stillBound=bound and mayDepart=mayLeave and bishop=pastor, OF assms])

lemma a_wish_for_quiet_does_not_release_the_bishop_who_can_still_fulfill_the_charge:
  fixes wishesQuiet bound mayLeave :: "'p \<Rightarrow> bool"
    and pastor :: "'p"
  assumes "wishesQuiet pastor"
    "bound pastor"
    "\<forall> p. mayLeave p \<longrightarrow> \<not> bound p"
  shows "\<exists> p. wishesQuiet p \<and> \<not> mayLeave p"
  by (rule lukes_plow_image_applies_to_the_pastor_who_wants_to_abandon_a_charge_that_still_binds[where wishesQuiet=wishesQuiet and bound=bound and mayLeave=mayLeave and pastor=pastor, OF assms])

lemma the_direction_of_a_natural_motion_cannot_by_itself_forbid_a_return_under_changed_conditions:
  fixes barred allowed :: "'t \<Rightarrow> bool"
    and first later :: "'t"
  assumes "barred first"
    "allowed later"
    "\<forall> t. allowed t \<longrightarrow> \<not> barred t"
  shows "first \<noteq> later \<and> \<not> barred later"
  using assms by metis

lemma a_temporary_impediment_removed_and_a_deposition_for_fault_do_not_have_the_same_effect_on_return_to_office:
  fixes recovered deposed eligible :: "'c \<Rightarrow> bool"
    and illness faultCase :: "'c"
  assumes "recovered illness"
    "deposed faultCase"
    "\<forall> c. recovered c \<longrightarrow> eligible c"
    "\<forall> c. deposed c \<longrightarrow> \<not> eligible c"
  shows "eligible illness \<and> \<not> eligible faultCase \<and> illness \<noteq> faultCase"
  using assms by metis

lemma the_permanence_of_a_consecrated_capacity_does_not_entail_its_continuous_exercise:
  fixes capacity exercise impeded :: "'t \<Rightarrow> bool"
    and now :: "'t"
  assumes "capacity now"
    "impeded now"
    "\<forall> t. impeded t \<longrightarrow> \<not> exercise t"
  shows "capacity now \<and> \<not> (\<forall> t. capacity t \<longrightarrow> exercise t)"
  using assms by blast

lemma a_present_impediment_to_operation_can_leave_the_relevant_power_in_place:
  fixes able blocked sees :: "'p \<Rightarrow> bool"
    and observer :: "'p"
  assumes "able observer \<and> blocked observer"
    "\<forall> p. blocked p \<longrightarrow> \<not> sees p"
  shows "\<exists> p. able p \<and> \<not> sees p"
  using assms by blast

lemma the_cited_canon_on_required_cession_supplies_an_exception_to_an_absolute_ban_on_relinquishing_care:
  fixes required unlawful :: "'c \<Rightarrow> bool"
    and petition :: "'c"
  assumes "required petition"
    "\<forall> c. required c \<longrightarrow> \<not> unlawful c"
  shows "\<not> (\<forall> c. unlawful c)"
  using assms by blast

end
