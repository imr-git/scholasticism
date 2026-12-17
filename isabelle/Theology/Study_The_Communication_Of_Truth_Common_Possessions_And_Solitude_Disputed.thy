theory Study_The_Communication_Of_Truth_Common_Possessions_And_Solitude_Disputed
  imports One_Final_End_Different_Offices_And_The_Limits_Of_Commission_Disputed
begin

lemma the_litteratura_of_the_psalm_gloss_has_a_narrower_reference_than_every_form_of_literary_learning:
  fixes studies trustsInLetter approvesRite :: "'p \<Rightarrow> bool"
    and reader :: "'p"
  assumes "studies reader"
    "\<not> approvesRite reader"
    "\<forall> p. trustsInLetter p \<longrightarrow> approvesRite p"
  shows "studies reader \<and> \<not> (\<forall> p. studies p \<longrightarrow> trustsInLetter p)"
  using assms by blast

lemma rejecting_reliance_on_the_literal_observance_leaves_room_for_the_study_of_sacred_doctrine:
  fixes studies trustsInLetter approvesRite :: "'p \<Rightarrow> bool"
    and reader :: "'p"
  assumes "studies reader"
    "\<not> approvesRite reader"
    "\<forall> p. trustsInLetter p \<longrightarrow> approvesRite p"
  shows "studies reader \<and> \<not> (\<forall> p. studies p \<longrightarrow> trustsInLetter p)"
  by (rule the_litteratura_of_the_psalm_gloss_has_a_narrower_reference_than_every_form_of_literary_learning[where studies=studies and trustsInLetter=trustsInLetter and approvesRite=approvesRite and reader=reader, OF assms])

lemma jeromes_studia_of_rival_factions_do_not_identify_a_literary_study_conducted_in_charity:
  fixes studies charitable builds divides :: "'a \<Rightarrow> bool"
    and inquiry :: "'a"
  assumes "studies inquiry \<and> charitable inquiry"
    "\<forall> a. studies a \<longrightarrow> charitable a \<longrightarrow> builds a"
    "\<forall> a. builds a \<longrightarrow> \<not> divides a"
  shows "builds inquiry \<and> \<not> (\<forall> a. studies a \<longrightarrow> divides a)"
  using assms by blast

lemma pauls_recognition_of_knowledge_and_his_appeal_for_concord_can_be_addressed_to_the_same_students:
  fixes studies charitable builds divides :: "'a \<Rightarrow> bool"
    and inquiry :: "'a"
  assumes "studies inquiry \<and> charitable inquiry"
    "\<forall> a. studies a \<longrightarrow> charitable a \<longrightarrow> builds a"
    "\<forall> a. builds a \<longrightarrow> \<not> divides a"
  shows "builds inquiry \<and> \<not> (\<forall> a. studies a \<longrightarrow> divides a)"
  by (rule jeromes_studia_of_rival_factions_do_not_identify_a_literary_study_conducted_in_charity[where studies=studies and charitable=charitable and builds=builds and divides=divides and inquiry=inquiry, OF assms])

lemma using_a_secular_discipline_in_service_of_sacred_learning_can_give_that_study_a_different_ultimate_end:
  fixes secularSubject servesDoctrine fits :: "'a \<Rightarrow> bool"
    and discipline :: "'a"
  assumes "secularSubject discipline"
    "servesDoctrine discipline"
    "\<forall> a. servesDoctrine a \<longrightarrow> fits a"
  shows "secularSubject discipline \<and> fits discipline"
  using assms by blast

lemma augustines_use_of_a_secondary_discipline_for_the_sake_of_those_he_teaches_specifies_its_vocational_relevance:
  fixes secularSubject servesDoctrine fits :: "'a \<Rightarrow> bool"
    and discipline :: "'a"
  assumes "secularSubject discipline"
    "servesDoctrine discipline"
    "\<forall> a. servesDoctrine a \<longrightarrow> fits a"
  shows "secularSubject discipline \<and> fits discipline"
  by (rule using_a_secular_discipline_in_service_of_sacred_learning_can_give_that_study_a_different_ultimate_end[where secularSubject=secularSubject and servesDoctrine=servesDoctrine and fits=fits and discipline=discipline, OF assms])

lemma jeromes_invitation_to_paulinus_to_learn_identifies_a_kind_of_study_appropriate_to_a_monk:
  fixes learned endures appropriate :: "'a \<Rightarrow> bool"
    and matter :: "'a"
  assumes "learned matter"
    "endures matter"
    "\<forall> a. learned a \<longrightarrow> endures a \<longrightarrow> appropriate a"
  shows "\<exists> a. learned a \<and> appropriate a"
  using assms by blast

lemma the_decretals_case_of_teaching_can_combine_contemplation_and_communication:
  fixes considers communicates :: "'a \<Rightarrow> bool"
    and solitary teacher :: "'a"
  assumes "considers solitary \<and> \<not> communicates solitary"
    "considers teacher \<and> communicates teacher"
  shows "(\<exists> a. considers a \<and> communicates a) \<and> \<not> (\<forall> a. considers a \<longrightarrow> communicates a)"
  by (rule sharing_the_fruit_of_contemplation_adds_an_act_for_the_neighbor[where considersTruth=considers and communicatesTruth=communicates and solitary=solitary and teacher=teacher, OF assms])

lemma instruction_directed_to_anothers_spiritual_good_qualifies_the_active_work_in_the_comparison:
  fixes considers communicates :: "'a \<Rightarrow> bool"
    and solitary teacher :: "'a"
  assumes "considers solitary \<and> \<not> communicates solitary"
    "considers teacher \<and> communicates teacher"
  shows "(\<exists> a. considers a \<and> communicates a) \<and> \<not> (\<forall> a. considers a \<longrightarrow> communicates a)"
  by (rule the_decretals_case_of_teaching_can_combine_contemplation_and_communication[where considers=considers and communicates=communicates and solitary=solitary and teacher=teacher, OF assms])

lemma the_merit_of_a_martyr_in_a_particular_case_does_not_fix_the_common_end_of_an_entire_institution:
  fixes member witness :: "'p \<Rightarrow> bool"
    and one another :: "'p"
  assumes "member one \<and> witness one"
    "member another \<and> \<not> witness another"
  shows "(\<exists> p. member p \<and> witness p) \<and> \<not> (\<forall> p. member p \<longrightarrow> witness p)"
  using assms by blast

lemma the_possible_personal_merit_of_a_witness_does_not_make_that_act_the_universal_description_of_the_communitys_work:
  fixes member witness :: "'p \<Rightarrow> bool"
    and one another :: "'p"
  assumes "member one \<and> witness one"
    "member another \<and> \<not> witness another"
  shows "(\<exists> p. member p \<and> witness p) \<and> \<not> (\<forall> p. member p \<longrightarrow> witness p)"
  by (rule the_merit_of_a_martyr_in_a_particular_case_does_not_fix_the_common_end_of_an_entire_institution[where member=member and witness=witness and one=one and another=another, OF assms])

lemma greater_severity_alone_does_not_establish_a_better_proportion_of_an_exercise_to_its_end:
  fixes stricter fitter :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "stricter first second"
    "\<not> fitter first second"
  shows "\<not> (\<forall> a d. stricter a d \<longrightarrow> fitter a d)"
  using assms by blast

lemma antonys_criterion_of_discernment_calls_for_a_comparison_of_fitness_to_the_end_in_addition_to_strictness:
  fixes stricter fitter :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and first second :: "'a"
  assumes "stricter first second"
    "\<not> fitter first second"
  shows "\<not> (\<forall> a d. stricter a d \<longrightarrow> fitter a d)"
  by (rule greater_severity_alone_does_not_establish_a_better_proportion_of_an_exercise_to_its_end[where stricter=stricter and fitter=fitter and first=first and second=second, OF assms])

lemma the_earlier_comparison_of_the_sisters_supplies_the_permanence_measure_for_marys_part:
  "greater_by_permanence HearingPart HospitalityPart"
  by (rule conjunct1[OF marys_good_part_can_be_ranked_by_its_permanence_while_the_goodness_of_both_parts_alone_gives_no_strict_order])

lemma the_command_to_sell_ones_goods_does_not_eliminate_the_possibility_of_a_common_fund_distributed_by_need:
  fixes common owned byNeed :: "'g \<Rightarrow> bool"
    and fund :: "'g"
  assumes "common fund"
    "byNeed fund"
    "\<not> owned fund"
  shows "\<exists> g. common g \<and> byNeed g \<and> \<not> owned g"
  by (rule renunciation_of_private_ownership_can_coexist_with_goods_held_for_common_needs[where heldInCommon=common and privatelyHeld=owned and distributedByNeed=byNeed and fund=fund, OF assms])

lemma a_greater_degree_of_an_instrumental_practice_does_not_necessarily_make_it_better_for_a_particular_end:
  fixes level :: "nat \<Rightarrow> nat"
    and target first higher :: "nat"
  assumes "level first = target"
    "target < level higher"
  shows "level first = target \<and> level higher \<noteq> target"
  using assms by auto

lemma ordinary_provision_for_a_later_day_can_serve_prayer_without_the_anxiety_forbidden_in_matthew:
  fixes reserved necessaryForInterval anxious :: "'a \<Rightarrow> bool"
    and stores :: "'a"
  assumes "reserved stores"
    "necessaryForInterval stores"
    "\<forall> a. necessaryForInterval a \<longrightarrow> \<not> anxious a"
  shows "reserved stores \<and> \<not> (\<forall> a. reserved a \<longrightarrow> anxious a)"
  using assms by blast

lemma provision_for_a_period_of_prayer_exposes_the_overbreadth_of_identifying_every_reserve_with_disordered_care:
  fixes reserved necessaryForInterval anxious :: "'a \<Rightarrow> bool"
    and stores :: "'a"
  assumes "reserved stores"
    "necessaryForInterval stores"
    "\<forall> a. necessaryForInterval a \<longrightarrow> \<not> anxious a"
  shows "reserved stores \<and> \<not> (\<forall> a. reserved a \<longrightarrow> anxious a)"
  by (rule ordinary_provision_for_a_later_day_can_serve_prayer_without_the_anxiety_forbidden_in_matthew[where reserved=reserved and necessaryForInterval=necessaryForInterval and anxious=anxious and stores=stores, OF assms])

lemma jeromes_warning_about_a_rich_community_does_not_apply_on_the_same_ground_to_a_common_store_of_necessities:
  fixes common excessive abused underWarning :: "'g \<Rightarrow> bool"
    and necessities :: "'g"
  assumes "common necessities"
    "\<not> excessive necessities \<and> \<not> abused necessities"
    "\<forall> g. underWarning g \<longrightarrow> excessive g \<or> abused g"
  shows "common necessities \<and> \<not> underWarning necessities"
  using assms by blast

lemma moderate_resources_for_the_needs_of_all_fall_outside_the_objection_to_individuals_enjoying_collective_excess:
  fixes common excessive abused underWarning :: "'g \<Rightarrow> bool"
    and necessities :: "'g"
  assumes "common necessities"
    "\<not> excessive necessities \<and> \<not> abused necessities"
    "\<forall> g. underWarning g \<longrightarrow> excessive g \<or> abused g"
  shows "common necessities \<and> \<not> underWarning necessities"
  by (rule jeromes_warning_about_a_rich_community_does_not_apply_on_the_same_ground_to_a_common_store_of_necessities[where common=common and excessive=excessive and abused=abused and underWarning=underWarning and necessities=necessities, OF assms])

lemma isaacs_refusal_of_possessions_for_fear_of_excess_is_not_a_refusal_of_every_provision_for_necessity:
  fixes receivedOffer recordedRefusal :: "'g \<Rightarrow> bool"
    and estate necessities :: "'g"
  assumes "receivedOffer estate"
    "recordedRefusal estate"
    "\<not> recordedRefusal necessities"
  shows "(\<exists> g. receivedOffer g \<and> recordedRefusal g) \<and> \<not> (\<forall> g. recordedRefusal g)"
  using assms by blast

lemma the_scope_of_gregorys_report_does_not_supply_a_universal_statement_about_what_isaac_declined:
  fixes receivedOffer recordedRefusal :: "'g \<Rightarrow> bool"
    and estate necessities :: "'g"
  assumes "receivedOffer estate"
    "recordedRefusal estate"
    "\<not> recordedRefusal necessities"
  shows "(\<exists> g. receivedOffer g \<and> recordedRefusal g) \<and> \<not> (\<forall> g. recordedRefusal g)"
  by (rule isaacs_refusal_of_possessions_for_fear_of_excess_is_not_a_refusal_of_every_provision_for_necessity[where receivedOffer=receivedOffer and recordedRefusal=recordedRefusal and estate=estate and necessities=necessities, OF assms])

lemma a_prohibition_on_what_travelers_carry_does_not_itself_exclude_reserves_held_by_the_community:
  fixes carried stored forbiddenForJourney :: "'g \<Rightarrow> bool"
    and provision :: "'g"
  assumes "stored provision"
    "\<not> carried provision"
    "\<forall> g. forbiddenForJourney g \<longrightarrow> carried g"
  shows "stored provision \<and> \<not> forbiddenForJourney provision"
  using assms by blast

lemma the_scope_of_the_disciples_travel_instruction_distinguishes_common_storage_from_what_is_carried:
  fixes carried stored forbiddenForJourney :: "'g \<Rightarrow> bool"
    and provision :: "'g"
  assumes "stored provision"
    "\<not> carried provision"
    "\<forall> g. forbiddenForJourney g \<longrightarrow> carried g"
  shows "stored provision \<and> \<not> forbiddenForJourney provision"
  by (rule a_prohibition_on_what_travelers_carry_does_not_itself_exclude_reserves_held_by_the_community[where carried=carried and stored=stored and forbiddenForJourney=forbiddenForJourney and provision=provision, OF assms])

lemma paulinuss_renunciation_of_his_estates_and_subsequent_administration_of_church_goods_distinguish_two_titles:
  fixes relinquished administers owns :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and paulinus :: "'p"
    and estates commonFund :: "'g"
  assumes "relinquished paulinus estates"
    "administers paulinus commonFund"
    "\<not> owns paulinus commonFund"
  shows "(\<exists> g. relinquished paulinus g) \<and> (\<exists> g. administers paulinus g \<and> \<not> owns paulinus g) \<and> \<not> (\<forall> g. administers paulinus g \<longrightarrow> owns paulinus g)"
  using assms by blast

lemma the_help_offered_by_a_companion_can_be_needed_during_training_and_already_possessed_afterward:
  fixes needsHelp benefitsFromHelp mature :: "'p \<Rightarrow> bool"
    and beginner trained :: "'p"
  assumes "needsHelp beginner"
    "\<forall> p. needsHelp p \<longrightarrow> benefitsFromHelp p"
    "mature trained \<and> \<not> needsHelp trained"
  shows "benefitsFromHelp beginner \<and> mature trained \<and> \<not> (\<forall> p. needsHelp p)"
  using assms by blast

lemma solomons_argument_from_mutual_assistance_retains_its_force_for_a_person_who_needs_that_assistance:
  fixes needsHelp benefitsFromHelp mature :: "'p \<Rightarrow> bool"
    and beginner trained :: "'p"
  assumes "needsHelp beginner"
    "\<forall> p. needsHelp p \<longrightarrow> benefitsFromHelp p"
    "mature trained \<and> \<not> needsHelp trained"
  shows "benefitsFromHelp beginner \<and> mature trained \<and> \<not> (\<forall> p. needsHelp p)"
  by (rule the_help_offered_by_a_companion_can_be_needed_during_training_and_already_possessed_afterward[where needsHelp=needsHelp and benefitsFromHelp=benefitsFromHelp and mature=mature and beginner=beginner and trained=trained, OF assms])

lemma matthews_promise_to_the_gathered_and_johns_promise_of_indwelling_can_hold_together:
  fixes gathered charity present :: "'p \<Rightarrow> bool"
    and member hermit :: "'p"
  assumes "gathered member"
    "charity hermit"
    "\<forall> p. gathered p \<longrightarrow> present p"
    "\<forall> p. charity p \<longrightarrow> present p"
  shows "present member \<and> present hermit"
  using assms by blast

lemma divine_indwelling_in_the_solitary_person_in_charity_is_compatible_with_the_promise_in_matthew_to_those_gathered:
  fixes gathered charity present :: "'p \<Rightarrow> bool"
    and member hermit :: "'p"
  assumes "gathered member"
    "charity hermit"
    "\<forall> p. gathered p \<longrightarrow> present p"
    "\<forall> p. charity p \<longrightarrow> present p"
  shows "present member \<and> present hermit"
  by (rule matthews_promise_to_the_gathered_and_johns_promise_of_indwelling_can_hold_together[where gathered=gathered and charity=charity and present=present and member=member and hermit=hermit, OF assms])

lemma readiness_to_obey_can_persist_when_an_actual_training_command_is_absent:
  fixes ready obeyingNow mature :: "'p \<Rightarrow> bool"
    and hermit :: "'p"
  assumes "ready hermit"
    "\<not> obeyingNow hermit"
    "mature hermit"
  shows "mature hermit \<and> \<not> (\<forall> p. ready p \<longrightarrow> obeyingNow p)"
  using assms by blast

lemma the_readiness_of_the_trained_person_is_distinct_from_the_learner_currently_exercising_obedience:
  fixes ready obeyingNow mature :: "'p \<Rightarrow> bool"
    and hermit :: "'p"
  assumes "ready hermit"
    "\<not> obeyingNow hermit"
    "mature hermit"
  shows "mature hermit \<and> \<not> (\<forall> p. ready p \<longrightarrow> obeyingNow p)"
  by (rule readiness_to_obey_can_persist_when_an_actual_training_command_is_absent[where ready=ready and obeyingNow=obeyingNow and mature=mature and hermit=hermit, OF assms])

lemma the_lamp_image_in_luke_does_not_assign_the_power_to_confer_a_public_office_to_the_person_who_might_hold_it:
  fixes prays benefits appointed :: "'p \<Rightarrow> bool"
    and hermit :: "'p"
  assumes "prays hermit"
    "\<forall> p. prays p \<longrightarrow> benefits p"
    "\<not> appointed hermit"
  shows "benefits hermit \<and> \<not> (\<forall> p. benefits p \<longrightarrow> appointed p)"
  using assms by blast

lemma augustines_account_of_prayer_gives_a_form_of_service_that_does_not_require_holding_a_public_teaching_office:
  fixes prays benefits appointed :: "'p \<Rightarrow> bool"
    and hermit :: "'p"
  assumes "prays hermit"
    "\<forall> p. prays p \<longrightarrow> benefits p"
    "\<not> appointed hermit"
  shows "benefits hermit \<and> \<not> (\<forall> p. benefits p \<longrightarrow> appointed p)"
  by (rule the_lamp_image_in_luke_does_not_assign_the_power_to_confer_a_public_office_to_the_person_who_might_hold_it[where prays=prays and benefits=benefits and appointed=appointed and hermit=hermit, OF assms])

lemma the_external_condition_of_being_alone_can_have_opposite_explanations_in_the_reading_of_aristotle:
  fixes alone hostile contemplative :: "'p \<Rightarrow> bool"
    and misanthrope hermit :: "'p"
  assumes "alone misanthrope \<and> hostile misanthrope"
    "alone hermit \<and> contemplative hermit \<and> \<not> hostile hermit"
  shows "(\<exists> p. alone p \<and> hostile p) \<and> (\<exists> p. alone p \<and> contemplative p) \<and> \<not> (\<forall> p. alone p \<longrightarrow> hostile p)"
  using assms by blast

lemma aristotles_exception_for_a_life_above_ordinary_society_is_distinct_from_the_rejection_of_others_through_hostility:
  fixes alone hostile contemplative :: "'p \<Rightarrow> bool"
    and misanthrope hermit :: "'p"
  assumes "alone misanthrope \<and> hostile misanthrope"
    "alone hermit \<and> contemplative hermit \<and> \<not> hostile hermit"
  shows "(\<exists> p. alone p \<and> hostile p) \<and> (\<exists> p. alone p \<and> contemplative p) \<and> \<not> (\<forall> p. alone p \<longrightarrow> hostile p)"
  by (rule the_external_condition_of_being_alone_can_have_opposite_explanations_in_the_reading_of_aristotle[where alone=alone and hostile=hostile and contemplative=contemplative and misanthrope=misanthrope and hermit=hermit, OF assms])

lemma augustines_praise_is_attached_to_intensity_of_prayer_in_the_solitary_people_he_describes:
  fixes solitary intent praisedAsHere :: "'p \<Rightarrow> bool"
    and contemplative other :: "'p"
  assumes "solitary contemplative \<and> intent contemplative"
    "solitary other \<and> \<not> intent other"
    "\<forall> p. praisedAsHere p \<longleftrightarrow> solitary p \<and> intent p"
  shows "praisedAsHere contemplative \<and> \<not> praisedAsHere other"
  using assms by blast

end
