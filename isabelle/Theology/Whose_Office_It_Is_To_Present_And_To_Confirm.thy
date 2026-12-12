theory Whose_Office_It_Is_To_Present_And_To_Confirm
  imports The_Increase_Of_Grace_And_Freedom_Of_Profession
begin

lemma an_adult_who_can_stand_refutes_sponsorship_only_if_its_purpose_is_exclusively_bodily_support:
  fixes adult :: "'p"
    and stands needsPresentation :: "'p \<Rightarrow> bool"
  assumes "stands adult"
    "\<forall> p. needsPresentation p \<longrightarrow> \<not> stands p"
  shows "\<not> needsPresentation adult"
  using assms by blast

lemma bodily_maturity_leaves_open_a_need_for_instruction_in_the_new_spiritual_office:
  fixes adult :: "'p"
    and bodilyMature spirituallyBeginning needsGuidance :: "'p \<Rightarrow> bool"
  assumes "bodilyMature adult \<and> spirituallyBeginning adult"
    "\<forall> p. spirituallyBeginning p \<longrightarrow> needsGuidance p"
  shows "needsGuidance adult \<and> \<not> (\<forall> p. bodilyMature p \<longrightarrow> \<not> needsGuidance p)"
  using assms by blast

lemma free_access_to_the_bishop_would_eliminate_a_sponsor_only_if_introduction_were_required_solely_to_gain_access:
  fixes recipient :: "'p"
    and member access requiresSponsor :: "'p \<Rightarrow> bool"
  assumes "member recipient"
    "\<forall> p. member p \<longrightarrow> access p"
    "\<forall> p. access p \<longrightarrow> \<not> requiresSponsor p"
  shows "\<not> requiresSponsor recipient"
  using assms by blast

lemma church_membership_and_prior_confirmation_identify_different_qualifications_for_presentation:
  fixes candidate :: "'p"
    and member confirmed mayPresent :: "'p \<Rightarrow> bool"
  assumes "member candidate"
    "\<not> confirmed candidate"
    "\<forall> p. mayPresent p \<longrightarrow> confirmed p"
  shows "(member candidate \<and> \<not> mayPresent candidate) \<and> \<not> (\<forall> p. member p \<longrightarrow> mayPresent p)"
  using assms by blast

lemma the_gender_objection_treats_a_proverbial_question_as_excluding_the_needed_strength_in_a_woman:
  fixes woman :: "'p"
    and steadfast mayPresent :: "'p \<Rightarrow> bool"
  assumes "\<not> steadfast woman"
    "\<forall> p. mayPresent p \<longrightarrow> steadfast p"
  shows "\<not> mayPresent woman"
  using assms by blast

lemma sharing_the_relevant_qualification_entails_equal_eligibility_for_male_and_female_sponsors:
  fixes male female :: "'p"
    and meetsCondition mayPresent :: "'p \<Rightarrow> bool"
  assumes "meetsCondition male \<and> meetsCondition female"
    "\<forall> p. meetsCondition p \<longrightarrow> mayPresent p"
  shows "mayPresent male \<and> mayPresent female"
  using assms by blast

lemma a_canonical_rule_about_spiritual_kinship_presupposes_holding_another_at_confirmation_as_a_recognized_relation:
  fixes sponsor child :: "'p"
    and holds receives kin :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "holds sponsor child"
    "\<forall> a b. receives a b \<or> holds a b \<longrightarrow> kin a b"
  shows "holds sponsor child \<and> kin sponsor child"
  using assms by blast

lemma the_gregorian_concession_as_quoted_by_the_objector_and_its_epistolary_wording_cover_different_recipient_stages:
  fixes waiting baptizedCase :: "'c"
    and absent awaits already epistle quotation :: "'c \<Rightarrow> bool"
  assumes "absent waiting \<and> awaits waiting"
    "absent baptizedCase \<and> already baptizedCase"
    "\<forall> c. awaits c \<longrightarrow> \<not> already c"
    "\<forall> c. epistle c \<longleftrightarrow> (absent c \<and> awaits c)"
    "\<forall> c. quotation c \<longleftrightarrow> (absent c \<and> already c)"
  shows "(epistle waiting \<and> \<not> quotation waiting) \<and> (quotation baptizedCase \<and> \<not> epistle baptizedCase)"
  by (rule the_recipient_still_to_be_baptized_and_the_recipient_already_baptized_are_different_conditions_in_the_two_texts_of_gregory[where candidate=waiting and baptizedCase=baptizedCase and lacksBishop=absent and awaits=awaits and already=already and gregorianRecipient=epistle and scholasticRecipient=quotation, OF assms(1-5)])

lemma a_single_grant_under_papal_authority_can_continue_while_the_distress_lasts_without_a_general_transfer_of_office:
  fixes first second usual :: "'c"
    and grant :: "'g"
    and distress absent permitted available :: "'c \<Rightarrow> bool"
    and covers :: "'g \<Rightarrow> 'c \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "distress first \<and> absent first"
    "distress second \<and> absent second"
    "\<forall> c. distress c \<longrightarrow> absent c \<longrightarrow> covers grant c"
    "\<forall> c. covers grant c \<longrightarrow> permitted c"
    "available usual"
    "\<forall> c. available c \<longrightarrow> \<not> permitted c"
  shows "(covers grant first \<and> covers grant second \<and> permitted first \<and> permitted second) \<and> \<not> (\<forall> c. permitted c) \<and> \<not> (\<forall> x y. covers grant x \<longrightarrow> covers grant y \<longrightarrow> x = y)"
  by (rule one_concession_for_the_distress_can_extend_to_several_occasions_without_creating_an_ordinary_presbyteral_office[where first=first and second=second and ordinaryCase=usual and letter=grant and distress=distress and lacksBishop=absent and allowed=permitted and bishopAvailable=available and covers=covers, OF assms(1-7)])

lemma greater_remission_in_baptism_sets_a_limit_on_ministerial_restrictions_only_under_a_single_ranking_of_rites:
  fixes baptism confirmation :: "'r"
    and priestMay :: "'r \<Rightarrow> bool"
    and strongerForRemission :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "strongerForRemission baptism confirmation"
    "priestMay baptism"
    "\<forall> x y. strongerForRemission x y \<longrightarrow> priestMay x \<longrightarrow> priestMay y"
  shows "priestMay confirmation"
  using assms by blast

lemma the_ranking_for_removing_evil_does_not_control_the_ranking_for_progress_in_good:
  fixes baptism confirmation :: "'r"
    and strength remission :: "'r \<Rightarrow> nat"
  assumes "strength baptism < strength confirmation"
    "remission confirmation < remission baptism"
  shows "\<not> (\<forall> x y. strength x < strength y \<longrightarrow> remission x < remission y)"
  by (rule superiority_for_strengthening_is_compatible_with_baptisms_priority_for_remission[where baptism=baptism and confirmation=confirmation and strength=strength and remission=remission, OF assms(1-2)])

lemma the_physicians_ordering_of_sites_would_govern_the_minister_only_if_every_lesser_site_were_included_in_his_competence:
  fixes crown forehead :: "'s"
    and higher :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and priestMay :: "'s \<Rightarrow> bool"
  assumes "higher crown forehead"
    "priestMay crown"
    "\<forall> x y. higher x y \<longrightarrow> priestMay x \<longrightarrow> priestMay y"
  shows "priestMay forehead"
  using assms by blast

lemma greater_completeness_of_the_signified_effect_can_ground_reservation_independently_of_the_rank_assigned_to_the_bodily_site:
  fixes initial completion :: "'r"
    and crown forehead :: "'s"
    and site :: "'r \<Rightarrow> 's"
    and dedication fullness reserved :: "'r \<Rightarrow> bool"
  assumes "site initial = crown"
    "site completion = forehead"
    "crown \<noteq> forehead"
    "dedication initial"
    "fullness completion"
    "\<forall> r. fullness r \<longrightarrow> reserved r"
  shows "(dedication initial \<and> reserved completion) \<and> initial \<noteq> completion"
proof -
  have sites: "site initial \<noteq> site completion \<and> initial \<noteq> completion" by (rule rabanus_identifies_two_sites_and_assigns_the_two_anointings_to_distinct_offices[where priestly=initial and episcopal=completion and crown=crown and forehead=forehead and site=site, OF assms(1-3)])
  show ?thesis using sites assms(4-6) by blast
qed

lemma the_decretals_argument_about_succession_gives_an_office_condition_for_the_valid_imposition_of_hands:
  fixes minister :: "'p"
    and actsValidly successor bishop :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. actsValidly p \<longrightarrow> successor p"
    "\<forall> p. successor p \<longrightarrow> bishop p"
    "\<not> bishop minister"
  shows "\<not> actsValidly minister"
  using assms by blast

lemma the_parallel_with_the_baptismal_vigils_prescribes_a_fixed_time_only_if_the_calendar_transfers_with_the_degree_of_necessity:
  fixes baptism confirmation :: "'r"
    and fixedTime :: "'r \<Rightarrow> bool"
    and moreNecessary :: "'r \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "moreNecessary baptism confirmation"
    "fixedTime baptism"
    "\<forall> x y. moreNecessary x y \<longrightarrow> fixedTime x \<longrightarrow> fixedTime y"
  shows "fixedTime confirmation"
  using assms by blast

lemma a_shared_solemn_calendar_leaves_other_dates_available_when_the_bishop_is_absent:
  fixes vigil later :: "'d"
    and solemn bishopPresent canConfer :: "'d \<Rightarrow> bool"
  assumes "solemn vigil"
    "\<not> bishopPresent vigil"
    "bishopPresent later"
    "\<forall> d. canConfer d \<longrightarrow> bishopPresent d"
    "\<forall> d. bishopPresent d \<longrightarrow> canConfer d"
  shows "(solemn vigil \<and> \<not> canConfer vigil) \<and> canConfer later"
  using assms by blast

lemma equal_devotion_would_yield_identical_fasting_rules_only_if_devotion_alone_determined_the_discipline:
  fixes washing sealing :: "'r"
    and requiresFast :: "'r \<Rightarrow> bool"
  assumes "\<not> requiresFast washing"
    "requiresFast sealing \<longrightarrow> requiresFast washing"
  shows "\<not> requiresFast sealing"
  using assms by blast

lemma ordinary_fasting_for_both_parties_and_a_necessity_exception_leave_room_for_the_sick_and_those_at_risk:
  fixes urgent :: "'c"
    and ministerFasts recipientFasts necessary withinRule :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. withinRule c \<longrightarrow> (necessary c \<or> (ministerFasts c \<and> recipientFasts c))"
    "withinRule urgent"
    "\<not> ministerFasts urgent \<or> \<not> recipientFasts urgent"
  shows "necessary urgent \<and> (\<forall> c. withinRule c \<longrightarrow> \<not> necessary c \<longrightarrow> ministerFasts c \<and> recipientFasts c)"
proof -
  have both: "(\<forall>c. withinRule c \<longrightarrow> \<not> necessary c \<longrightarrow> ministerFasts c \<and> recipientFasts c) \<and> (\<forall>c. withinRule c \<longrightarrow> (\<not> ministerFasts c \<or> \<not> recipientFasts c) \<longrightarrow> necessary c)" by (rule the_ordinary_fast_concerns_both_parties_and_a_failure_of_either_requires_necessity_under_this_rule[where withinDiscipline=withinRule and necessary=necessary and recipientFasts=recipientFasts and ministerFasts=ministerFasts, OF assms(1)])
  show ?thesis using both assms(2-3) by blast
qed

lemma the_pentecost_argument_selects_a_blessing_date_by_the_event_signified_by_chrism:
  fixes pentecost supper :: "'d"
    and feastOfGift chosen :: "'d \<Rightarrow> bool"
  assumes "feastOfGift pentecost"
    "\<forall> d. feastOfGift d \<longrightarrow> chosen d"
    "\<forall> x y. chosen x \<longrightarrow> chosen y \<longrightarrow> x = y"
    "supper \<noteq> pentecost"
  shows "chosen pentecost \<and> \<not> chosen supper"
  using assms by blast

lemma a_day_may_be_preferred_for_the_blessing_although_the_permission_to_bless_extends_to_other_days:
  fixes supper pentecost :: "'d"
    and allowed reachesParishes commemoratesSupper fitting :: "'d \<Rightarrow> bool"
  assumes "\<forall> d. allowed d"
    "reachesParishes supper"
    "commemoratesSupper supper"
    "\<forall> d. reachesParishes d \<longrightarrow> commemoratesSupper d \<longrightarrow> fitting d"
    "supper \<noteq> pentecost"
  shows "(allowed supper \<and> fitting supper) \<and> allowed pentecost \<and> \<not> (\<forall> d. allowed d \<longrightarrow> d = supper)"
  using assms by metis

lemma the_appeal_to_church_practice_infers_fitness_through_the_premise_of_guidance:
  fixes custom :: "'r"
    and observed guided fitting :: "'r \<Rightarrow> bool"
  assumes "observed custom"
    "\<forall> r. observed r \<longrightarrow> guided r"
    "\<forall> r. guided r \<longrightarrow> fitting r"
  shows "guided custom \<and> fitting custom"
  using assms by blast

end
