theory A_Delegated_Ministry_Business_For_A_Neighbor_And_Work_For_Support_Disputed
  imports Works_Of_The_Religious The_Relative_Place_Of_Obedience_And_The_Gravity_Of_A_Regular_Fault_Disputed
begin

lemma jurisdiction_not_received_by_profession_alone_can_be_received_by_a_person_who_has_professed:
  fixes monk viaProfession commissioned authorized :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "monk minister \<and> \<not> viaProfession minister"
    "commissioned minister"
    "\<forall> p. commissioned p \<longrightarrow> authorized p"
  shows "monk minister \<and> \<not> viaProfession minister \<and> authorized minister"
  using assms by blast

lemma the_absence_of_authorization_from_the_monastic_state_itself_does_not_disqualify_the_monk_from_authorization:
  fixes monk viaProfession commissioned authorized :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "monk minister \<and> \<not> viaProfession minister"
    "commissioned minister"
    "\<forall> p. commissioned p \<longrightarrow> authorized p"
  shows "monk minister \<and> \<not> viaProfession minister \<and> authorized minister"
  by (rule jurisdiction_not_received_by_profession_alone_can_be_received_by_a_person_who_has_professed[where monk=monk and viaProfession=viaProfession and commissioned=commissioned and authorized=authorized and minister=minister, OF assms])

lemma a_commissioned_monk_supplies_a_counterexample_to_reading_the_canonical_restriction_as_an_absolute_exclusion:
  fixes monk commissioned authorized :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "monk minister"
    "commissioned minister"
    "\<forall> p. commissioned p \<longrightarrow> authorized p"
  shows "\<exists> p. monk p \<and> authorized p"
  by (rule profession_leaves_the_question_of_jurisdiction_to_a_further_authorization[where professed=monk and commissioned=commissioned and authorized=authorized and minister=minister, OF assms])

lemma the_decree_read_as_excluding_usurpation_still_allows_a_commission_for_the_act_in_question:
  fixes appointed usurped lawful :: "'a \<Rightarrow> bool"
    and delegated selfAppointed :: "'a"
  assumes "appointed delegated"
    "usurped selfAppointed"
    "\<forall> a. appointed a \<longrightarrow> lawful a"
    "\<forall> a. usurped a \<longrightarrow> \<not> lawful a"
  shows "lawful delegated \<and> \<not> lawful selfAppointed"
  using assms by blast

lemma the_incompatibility_of_ordinary_care_with_a_monastic_schedule_does_not_exclude_an_occasional_commission:
  fixes assigned reserved :: "'t \<Rightarrow> bool"
    and visit office :: "'t"
  assumes "assigned visit"
    "reserved office"
    "\<forall> t. reserved t \<longrightarrow> \<not> assigned t"
  shows "(\<exists> t. assigned t) \<and> \<not> (\<forall> t. assigned t)"
  using assms by blast

lemma a_superiors_occasional_commission_can_leave_time_for_observance_under_the_monastic_rule:
  fixes assigned reserved :: "'t \<Rightarrow> bool"
    and visit office :: "'t"
  assumes "assigned visit"
    "reserved office"
    "\<forall> t. reserved t \<longrightarrow> \<not> assigned t"
  shows "(\<exists> t. assigned t) \<and> \<not> (\<forall> t. assigned t)"
  by (rule the_incompatibility_of_ordinary_care_with_a_monastic_schedule_does_not_exclude_an_occasional_commission[where assigned=assigned and reserved=reserved and visit=visit and office=office, OF assms])

lemma the_decree_on_priest_monks_provides_an_instance_in_which_orders_and_monastic_profession_coexist:
  fixes monk priest licensed :: "'p \<Rightarrow> bool"
    and minister :: "'p"
  assumes "monk minister \<and> priest minister"
    "\<forall> p. monk p \<longrightarrow> priest p \<longrightarrow> licensed p"
  shows "\<exists> p. monk p \<and> priest p \<and> licensed p"
  using assms by blast

lemma pauls_prohibition_of_entanglement_for_gain_does_not_exclude_an_action_for_a_neighbors_need:
  fixes forGain charitable authorized moderate permitted :: "'a \<Rightarrow> bool"
    and investment service :: "'a"
  assumes "forGain investment"
    "charitable service \<and> authorized service \<and> moderate service"
    "\<forall> a. forGain a \<longrightarrow> \<not> permitted a"
    "\<forall> a. charitable a \<longrightarrow> authorized a \<longrightarrow> moderate a \<longrightarrow> permitted a"
  shows "\<not> permitted investment \<and> permitted service"
  using assms by blast

lemma the_reason_excluding_cupidity_leaves_room_for_a_moderate_authorized_service_of_charity:
  fixes forGain charitable authorized moderate permitted :: "'a \<Rightarrow> bool"
    and investment service :: "'a"
  assumes "forGain investment"
    "charitable service \<and> authorized service \<and> moderate service"
    "\<forall> a. forGain a \<longrightarrow> \<not> permitted a"
    "\<forall> a. charitable a \<longrightarrow> authorized a \<longrightarrow> moderate a \<longrightarrow> permitted a"
  shows "\<not> permitted investment \<and> permitted service"
  by (rule pauls_prohibition_of_entanglement_for_gain_does_not_exclude_an_action_for_a_neighbors_need[where forGain=forGain and charitable=charitable and authorized=authorized and moderate=moderate and permitted=permitted and investment=investment and service=service, OF assms])

lemma undertaking_someone_elses_business_because_of_need_can_supply_an_instance_of_charity_without_private_profit:
  fixes need serves profit :: "'a \<Rightarrow> bool"
    and matter :: "'a"
  assumes "need matter"
    "\<forall> a. need a \<longrightarrow> serves a"
    "\<not> profit matter"
  shows "\<exists> a. serves a \<and> \<not> profit a"
  by (rule temporal_business_can_be_undertaken_for_a_neighbors_necessary_good[where necessaryForNeighbor=need and servesCharity=serves and privateProfit=profit and undertaking=matter, OF assms])

lemma the_neighbors_necessity_gives_the_case_an_end_distinct_from_officious_interest:
  fixes need serves profit :: "'a \<Rightarrow> bool"
    and matter :: "'a"
  assumes "need matter"
    "\<forall> a. need a \<longrightarrow> serves a"
    "\<not> profit matter"
  shows "\<exists> a. serves a \<and> \<not> profit a"
  by (rule undertaking_someone_elses_business_because_of_need_can_supply_an_instance_of_charity_without_private_profit[where need=need and serves=serves and profit=profit and matter=matter, OF assms])

lemma one_royal_court_can_be_the_place_of_visits_ordered_to_different_ends:
  fixes place :: "'a \<Rightarrow> 's"
    and justified :: "'a \<Rightarrow> bool"
    and intercession display :: "'a"
    and court :: "'s"
  assumes "place intercession = court \<and> justified intercession"
    "place display = court \<and> \<not> justified display"
  shows "place intercession = place display \<and> justified intercession \<and> \<not> justified display"
  using assms by auto

lemma elishas_offer_to_speak_to_the_king_and_johns_rebuke_qualify_the_warning_about_the_royal_court:
  fixes place :: "'a \<Rightarrow> 's"
    and justified :: "'a \<Rightarrow> bool"
    and intercession display :: "'a"
    and court :: "'s"
  assumes "place intercession = court \<and> justified intercession"
    "place display = court \<and> \<not> justified display"
  shows "place intercession = place display \<and> justified intercession \<and> \<not> justified display"
  by (rule one_royal_court_can_be_the_place_of_visits_ordered_to_different_ends[where place=place and justified=justified and intercession=intercession and display=display and court=court, OF assms])

lemma pauls_recommendation_of_phoebe_supplies_a_particular_business_in_which_assistance_is_called_for:
  fixes isHerBusiness needsHelp shouldAssist :: "'a \<Rightarrow> bool"
    and matter :: "'a"
  assumes "isHerBusiness matter \<and> needsHelp matter"
    "\<forall> a. isHerBusiness a \<longrightarrow> needsHelp a \<longrightarrow> shouldAssist a"
  shows "\<exists> a. isHerBusiness a \<and> shouldAssist a"
  using assms by blast

lemma the_same_need_for_food_can_bind_a_religious_and_a_layperson_to_the_same_means_of_securing_it:
  fixes lacks needs obliged :: "'p \<Rightarrow> bool"
    and religious layperson :: "'p"
  assumes "lacks religious \<and> needs religious"
    "lacks layperson \<and> needs layperson"
    "\<forall> p. lacks p \<longrightarrow> needs p \<longrightarrow> obliged p"
  shows "obliged religious \<and> obliged layperson"
  by (rule the_necessity_of_manual_labor_can_turn_on_the_absence_of_other_support[where lacksOtherSupport=lacks and mustSecureFood=needs and obligedToWork=obliged and religious=religious and layperson=layperson, OF assms])

lemma the_natural_requirement_of_subsistence_reaches_people_in_both_states_when_work_is_the_only_available_means:
  fixes lacks needs obliged :: "'p \<Rightarrow> bool"
    and religious layperson :: "'p"
  assumes "lacks religious \<and> needs religious"
    "lacks layperson \<and> needs layperson"
    "\<forall> p. lacks p \<longrightarrow> needs p \<longrightarrow> obliged p"
  shows "obliged religious \<and> obliged layperson"
  by (rule the_same_need_for_food_can_bind_a_religious_and_a_layperson_to_the_same_means_of_securing_it[where lacks=lacks and needs=needs and obliged=obliged and religious=religious and layperson=layperson, OF assms])

lemma a_reply_to_those_who_deny_permission_to_work_does_not_establish_a_duty_to_work_in_every_circumstance:
  fixes mayWork supported mustByThisGround :: "'p \<Rightarrow> bool"
    and worker :: "'p"
  assumes "mayWork worker"
    "supported worker"
    "\<forall> p. mustByThisGround p \<longrightarrow> \<not> supported p"
  shows "mayWork worker \<and> \<not> mustByThisGround worker"
  using assms by blast

lemma augustines_defense_of_the_permission_to_work_leaves_open_the_case_of_support_from_another_source:
  fixes mayWork supported mustByThisGround :: "'p \<Rightarrow> bool"
    and worker :: "'p"
  assumes "mayWork worker"
    "supported worker"
    "\<forall> p. mustByThisGround p \<longrightarrow> \<not> supported p"
  shows "mayWork worker \<and> \<not> mustByThisGround worker"
  by (rule a_reply_to_those_who_deny_permission_to_work_does_not_establish_a_duty_to_work_in_every_circumstance[where mayWork=mayWork and supported=supported and mustByThisGround=mustByThisGround and worker=worker, OF assms])

lemma one_speaker_can_meet_the_needs_of_many_hearers_without_requiring_every_member_to_stop_other_work:
  fixes owesTeaching otherWork freeForTeaching :: "'p \<Rightarrow> bool"
    and lecturer artisan :: "'p"
  assumes "owesTeaching lecturer"
    "\<forall> p. owesTeaching p \<longrightarrow> freeForTeaching p"
    "otherWork artisan"
    "\<forall> p. otherWork p \<longrightarrow> \<not> freeForTeaching p"
  shows "freeForTeaching lecturer \<and> \<not> (\<forall> p. freeForTeaching p)"
  using assms by blast

lemma the_communitys_public_teacher_and_the_member_engaged_in_private_study_can_have_different_claims_on_working_time:
  fixes owesTeaching otherWork freeForTeaching :: "'p \<Rightarrow> bool"
    and lecturer artisan :: "'p"
  assumes "owesTeaching lecturer"
    "\<forall> p. owesTeaching p \<longrightarrow> freeForTeaching p"
    "otherWork artisan"
    "\<forall> p. otherWork p \<longrightarrow> \<not> freeForTeaching p"
  shows "freeForTeaching lecturer \<and> \<not> (\<forall> p. freeForTeaching p)"
  by (rule one_speaker_can_meet_the_needs_of_many_hearers_without_requiring_every_member_to_stop_other_work[where owesTeaching=owesTeaching and otherWork=otherWork and freeForTeaching=freeForTeaching and lecturer=lecturer and artisan=artisan, OF assms])

lemma whether_work_is_required_for_alms_depends_on_an_obligation_to_give_and_the_means_available:
  fixes mustGive hasOther mustWork :: "'c \<Rightarrow> bool"
    and urgent supplied :: "'c"
  assumes "mustGive urgent \<and> \<not> hasOther urgent"
    "hasOther supplied"
    "\<forall> c. mustWork c \<longleftrightarrow> mustGive c \<and> \<not> hasOther c"
  shows "mustWork urgent \<and> \<not> mustWork supplied"
  using assms by blast

lemma the_gloss_on_luke_can_be_applied_to_cases_where_an_obligatory_gift_has_no_other_available_means:
  fixes mustGive hasOther mustWork :: "'c \<Rightarrow> bool"
    and urgent supplied :: "'c"
  assumes "mustGive urgent \<and> \<not> hasOther urgent"
    "hasOther supplied"
    "\<forall> c. mustWork c \<longleftrightarrow> mustGive c \<and> \<not> hasOther c"
  shows "mustWork urgent \<and> \<not> mustWork supplied"
  by (rule whether_work_is_required_for_alms_depends_on_an_obligation_to_give_and_the_means_available[where mustGive=mustGive and hasOther=hasOther and mustWork=mustWork and urgent=urgent and supplied=supplied, OF assms])

lemma pauls_manual_work_on_one_occasion_may_avoid_a_burden_even_when_support_could_rightfully_be_received:
  fixes works hasRight waives avoidsBurden :: "'a \<Rightarrow> bool"
    and occasion :: "'a"
  assumes "works occasion"
    "hasRight occasion \<and> waives occasion"
    "\<forall> a. hasRight a \<longrightarrow> waives a \<longrightarrow> avoidsBurden a"
  shows "works occasion \<and> hasRight occasion \<and> avoidsBurden occasion"
  using assms by blast

lemma pauls_waiver_of_support_can_serve_a_preaching_purpose_beyond_earning_food_that_he_could_obtain_no_other_way:
  fixes works hasRight waives avoidsBurden :: "'a \<Rightarrow> bool"
    and occasion :: "'a"
  assumes "works occasion"
    "hasRight occasion \<and> waives occasion"
    "\<forall> a. hasRight a \<longrightarrow> waives a \<longrightarrow> avoidsBurden a"
  shows "works occasion \<and> hasRight occasion \<and> avoidsBurden occasion"
  by (rule pauls_manual_work_on_one_occasion_may_avoid_a_burden_even_when_support_could_rightfully_be_received[where works=works and hasRight=hasRight and waives=waives and avoidsBurden=avoidsBurden and occasion=occasion, OF assms])

lemma the_address_to_every_brother_in_second_thessalonians_does_not_restrict_the_recipient_to_the_religious_state:
  fixes brother addressed :: "'p \<Rightarrow> bool"
    and monk layperson :: "'p"
  assumes "brother monk"
    "brother layperson"
    "\<forall> p. brother p \<longrightarrow> addressed p"
  shows "addressed monk \<and> addressed layperson"
  using assms by blast

end
