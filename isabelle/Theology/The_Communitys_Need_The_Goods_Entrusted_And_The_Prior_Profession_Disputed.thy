theory The_Communitys_Need_The_Goods_Entrusted_And_The_Prior_Profession_Disputed
  imports The_Work_Of_Oversight_The_Summons_And_The_Electors_Judgment_Disputed
begin

datatype mission_reading = SpiritualReliance | SupportPermitted | LimitedMandate
fun material_permission :: "mission_reading \<Rightarrow> bool" where
 "material_permission SupportPermitted=True" | "material_permission _=False"
fun first_mission_order :: "mission_reading \<Rightarrow> bool" where
 "first_mission_order LimitedMandate=True" | "first_mission_order _=False"
fun warns_about_reliance :: "mission_reading \<Rightarrow> bool" where
 "warns_about_reliance SpiritualReliance=True" | "warns_about_reliance _=False"
lemma the_pastoral_obligation_in_johns_shepherd_discourse_is_breached_where_the_peoples_needed_care_would_be_lost:
  fixes needPersonal covered permitted :: "'c \<Rightarrow> bool"
    and obligation :: "'c"
  assumes "needPersonal obligation"
    "\<forall> c. needPersonal c \<longrightarrow> \<not> covered c"
    "\<forall> c. permitted c \<longrightarrow> covered c"
  shows "\<not> permitted obligation"
  by (rule leaving_a_flock_depends_on_whether_its_care_can_be_supplied[where needsPersonalPresence=needPersonal and sufficientlyCoveredAtAbsence=covered and lawfulAbsence=permitted and crisis=obligation, OF assms])

lemma the_hirelings_subordination_of_the_flocks_good_to_private_gain_is_a_question_of_motive_and_effect:
  fixes absent losesCare hireling :: "'p \<Rightarrow> bool"
    and pastor :: "'p"
  assumes "absent pastor \<and> \<not> losesCare pastor"
    "\<forall> p. hireling p \<longrightarrow> losesCare p"
  shows "absent pastor \<and> \<not> hireling pastor"
  using assms by blast

lemma provoking_a_friend_to_care_in_gregorys_reading_of_proverbs_specifies_a_responsibility_for_an_end:
  fixes careDelivered doesPersonally pledgeMet :: "'p \<Rightarrow> bool"
    and pastor :: "'p"
  assumes "careDelivered pastor \<and> \<not> doesPersonally pastor"
    "\<forall> p. careDelivered p \<longrightarrow> pledgeMet p"
  shows "pledgeMet pastor \<and> \<not> doesPersonally pastor"
  using assms by blast

lemma a_pastoral_undertaking_can_be_fulfilled_through_adequate_care_provided_by_another:
  fixes careDelivered doesPersonally pledgeMet :: "'p \<Rightarrow> bool"
    and pastor :: "'p"
  assumes "careDelivered pastor \<and> \<not> doesPersonally pastor"
    "\<forall> p. careDelivered p \<longrightarrow> pledgeMet p"
  shows "pledgeMet pastor \<and> \<not> doesPersonally pastor"
  by (rule provoking_a_friend_to_care_in_gregorys_reading_of_proverbs_specifies_a_responsibility_for_an_end[where careDelivered=careDelivered and doesPersonally=doesPersonally and pledgeMet=pledgeMet and pastor=pastor, OF assms])

lemma an_obligation_to_pastoral_perfection_has_its_own_object_and_need_not_be_an_obligation_to_every_kind_of_perfection:
  fixes pastoral monastic :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "pastoral bishop"
    "\<not> monastic bishop"
  shows "\<not> (\<forall> p. pastoral p \<longrightarrow> monastic p)"
  using assms by blast

lemma an_impeded_pastor_can_remain_committed_to_serve_when_both_opportunity_and_need_return:
  fixes opportunity need duty :: "'c \<Rightarrow> bool"
    and later :: "'c"
  assumes "opportunity later \<and> need later"
    "\<forall> c. opportunity c \<longrightarrow> need c \<longrightarrow> duty c"
  shows "duty later"
  using assms by blast

lemma matthews_instruction_and_johns_warning_can_be_read_together_by_referring_each_to_the_care_the_community_needs:
  fixes indispensable careSupplied mayBeAbsent :: "'c \<Rightarrow> bool"
    and dependent supplied :: "'c"
  assumes "indispensable dependent"
    "careSupplied supplied"
    "\<forall> c. indispensable c \<longrightarrow> \<not> mayBeAbsent c"
    "\<forall> c. careSupplied c \<longrightarrow> mayBeAbsent c"
  shows "\<not> mayBeAbsent dependent \<and> mayBeAbsent supplied \<and> dependent \<noteq> supplied"
  using assms by metis

lemma a_counsel_about_poverty_would_bind_every_bishop_only_if_vowed_or_necessary_to_the_pastoral_work:
  fixes vowed requiredByOffice bound :: "'p \<Rightarrow> bool"
    and bishop :: "'p"
  assumes "\<not> vowed bishop"
    "\<not> requiredByOffice bishop"
    "\<forall> p. bound p \<longrightarrow> vowed p \<or> requiredByOffice p"
  shows "\<not> bound bishop"
  by (rule an_episcopal_undertaking_does_not_of_itself_include_a_vow_of_poverty[where vowedPoverty=vowed and officeRequiresPoverty=requiredByOffice and obligedToRenounce=bound and bishop=bishop, OF assms])

lemma abrahams_possessions_and_the_call_to_perfection_supply_a_test_for_equating_perfection_with_poverty:
  fixes wealthy called capableOfEnd :: "'p \<Rightarrow> bool"
    and abraham :: "'p"
  assumes "wealthy abraham"
    "called abraham"
    "\<forall> p. called p \<longrightarrow> capableOfEnd p"
  shows "capableOfEnd abraham \<and> \<not> (\<forall> p. wealthy p \<longrightarrow> \<not> capableOfEnd p)"
  using assms by blast

lemma extending_the_instruction_for_the_apostolic_mission_to_every_successor_requires_a_premise_about_its_duration:
  fixes mission binding :: "'t \<Rightarrow> bool"
    and first later :: "'t"
  assumes "mission first \<and> binding first"
    "mission later \<and> \<not> binding later"
  shows "binding first \<and> \<not> (\<forall> t. mission t \<longrightarrow> binding t)"
  using assms by blast

lemma the_three_reported_readings_of_the_mission_discourse_distinguish_reliance_permission_and_a_limited_command:
  "(\<forall>r. warns_about_reliance r \<or> material_permission r \<or> first_mission_order r) \<and>
   (\<forall>r. material_permission r \<longrightarrow> \<not>first_mission_order r) \<and>
   (\<forall>r. first_mission_order r \<longrightarrow> \<not>warns_about_reliance r) \<and>
   (\<forall>r. warns_about_reliance r \<longrightarrow> \<not>material_permission r)"
proof -
  have alternatives: "\<And>r. (warns_about_reliance r \<or> material_permission r \<or> first_mission_order r) \<and>
       (material_permission r \<longrightarrow> \<not>first_mission_order r) \<and>
       (first_mission_order r \<longrightarrow> \<not>warns_about_reliance r) \<and>
       (warns_about_reliance r \<longrightarrow> \<not>material_permission r)"
  proof -
    fix r
    show "(warns_about_reliance r \<or> material_permission r \<or> first_mission_order r) \<and>
       (material_permission r \<longrightarrow> \<not>first_mission_order r) \<and>
       (first_mission_order r \<longrightarrow> \<not>warns_about_reliance r) \<and>
       (warns_about_reliance r \<longrightarrow> \<not>material_permission r)" by (cases r) simp_all
  qed
  from alternatives show ?thesis by blast
qed

lemma jeromes_account_of_the_lords_portion_concerns_competing_attachment_to_the_goods_possessed:
  fixes holds neglects divided :: "'p \<Rightarrow> bool"
    and cleric :: "'p"
  assumes "holds cleric \<and> \<not> neglects cleric"
    "\<forall> p. divided p \<longrightarrow> neglects p"
  shows "holds cleric \<and> \<not> divided cleric"
  using assms by blast

lemma the_possession_that_diminishes_divine_service_is_identified_by_its_effect_on_attention:
  fixes holds neglects divided :: "'p \<Rightarrow> bool"
    and cleric :: "'p"
  assumes "holds cleric \<and> \<not> neglects cleric"
    "\<forall> p. divided p \<longrightarrow> neglects p"
  shows "holds cleric \<and> \<not> divided cleric"
  by (rule jeromes_account_of_the_lords_portion_concerns_competing_attachment_to_the_goods_possessed[where holds=holds and neglects=neglects and divided=divided and cleric=cleric, OF assms])

lemma a_canon_permitting_a_bishop_to_leave_private_property_to_heirs_presupposes_a_case_of_private_ownership:
  fixes bishop :: "'p \<Rightarrow> bool"
    and leavesToHeirs owns :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and holder :: "'p"
    and good :: "'g"
  assumes "bishop holder"
    "leavesToHeirs holder good"
    "\<forall> p g. leavesToHeirs p g \<longrightarrow> owns p g"
  shows "\<not> (\<forall> p g. bishop p \<longrightarrow> \<not> owns p g)"
  using assms by blast

lemma ambroses_obligation_to_meet_need_does_not_depend_solely_on_property_belonging_to_the_church:
  fixes privateGood underCharge dueFromCharity :: "'g \<Rightarrow> bool"
    and possession :: "'g"
  assumes "privateGood possession \<and> \<not> underCharge possession"
    "\<forall> g. privateGood g \<longrightarrow> dueFromCharity g"
  shows "dueFromCharity possession \<and> \<not> (\<forall> g. dueFromCharity g \<longrightarrow> underCharge g)"
  using assms by blast

lemma the_evaluation_of_a_particular_urgent_need_requires_more_than_the_generic_fact_of_ownership:
  fixes owns ableAndNeeded dueNow :: "'c \<Rightarrow> bool"
    and urgent ordinary :: "'c"
  assumes "owns urgent \<and> ableAndNeeded urgent"
    "owns ordinary \<and> \<not> dueNow ordinary"
    "\<forall> c. ableAndNeeded c \<longrightarrow> dueNow c"
  shows "dueNow urgent \<and> \<not> (\<forall> c. owns c \<longrightarrow> dueNow c)"
  using assms by blast

lemma the_prophets_rebuke_about_the_property_of_the_poor_requires_identifying_which_goods_were_entrusted_for_that_use:
  fixes entrusted owned disposable :: "'g \<Rightarrow> bool"
    and church privateItem :: "'g"
  assumes "entrusted church"
    "owned privateItem"
    "\<forall> g. entrusted g \<longrightarrow> \<not> disposable g"
  shows "owned privateItem \<and> \<not> disposable church"
  by (rule administration_of_ecclesiastical_goods_differs_from_ownership_of_private_goods[where entrusted=entrusted and privatelyOwned=owned and freelyDisposable=disposable and churchFund=church and personalGood=privateItem, OF assms])

lemma relieving_a_relatives_need_and_enriching_the_relative_are_different_uses_of_a_personal_allotment:
  fixes personalShare relieves enrichment permitted :: "'a \<Rightarrow> bool"
    and gift luxury :: "'a"
  assumes "personalShare gift \<and> relieves gift"
    "enrichment luxury"
    "\<forall> a. personalShare a \<longrightarrow> relieves a \<longrightarrow> permitted a"
    "\<forall> a. enrichment a \<longrightarrow> \<not> permitted a"
  shows "permitted gift \<and> \<not> permitted luxury \<and> gift \<noteq> luxury"
  using assms by metis

lemma first_timothys_provision_for_widows_keeps_community_resources_available_for_those_who_truly_need_them:
  fixes ownSupport urgentNeed avoidFund :: "'c \<Rightarrow> bool"
    and caseOfNeed :: "'c"
  assumes "ownSupport caseOfNeed"
    "urgentNeed caseOfNeed"
    "\<forall> c. ownSupport c \<longrightarrow> urgentNeed c \<longrightarrow> avoidFund c"
  shows "avoidFund caseOfNeed"
  using assms by blast

lemma available_private_support_and_the_present_need_of_others_jointly_specify_the_conflict:
  fixes ownSupport urgentNeed avoidFund :: "'c \<Rightarrow> bool"
    and caseOfNeed :: "'c"
  assumes "ownSupport caseOfNeed"
    "urgentNeed caseOfNeed"
    "\<forall> c. ownSupport c \<longrightarrow> urgentNeed c \<longrightarrow> avoidFund c"
  shows "avoidFund caseOfNeed"
  by (rule first_timothys_provision_for_widows_keeps_community_resources_available_for_those_who_truly_need_them[where ownSupport=ownSupport and urgentNeed=urgentNeed and avoidFund=avoidFund and caseOfNeed=caseOfNeed, OF assms])

lemma setting_aside_a_surplus_for_the_churchs_future_common_good_can_be_a_faithful_use_of_the_entrusted_goods:
  fixes futureProvision immediateGift approved :: "'a \<Rightarrow> bool"
    and reserve :: "'a"
  assumes "futureProvision reserve \<and> \<not> immediateGift reserve"
    "\<forall> a. futureProvision a \<longrightarrow> approved a"
  shows "approved reserve \<and> \<not> (\<forall> a. approved a \<longrightarrow> immediateGift a)"
  using assms by blast

lemma the_present_need_of_the_poor_changes_the_permissibility_of_saving_an_apparent_surplus_for_tomorrow:
  fixes urgent forCommonFuture mayReserve :: "'c \<Rightarrow> bool"
    and calm crisis :: "'c"
  assumes "\<not> urgent calm \<and> forCommonFuture calm"
    "urgent crisis"
    "\<forall> c. \<not> urgent c \<longrightarrow> forCommonFuture c \<longrightarrow> mayReserve c"
    "\<forall> c. urgent c \<longrightarrow> \<not> mayReserve c"
  shows "mayReserve calm \<and> \<not> mayReserve crisis"
  using assms by blast

lemma release_from_the_yoke_of_the_rule_can_have_a_limited_scope_where_one_observance_and_the_new_office_conflict:
  fixes conflicting released :: "'a \<Rightarrow> bool"
    and solitude study :: "'a"
  assumes "conflicting solitude"
    "\<not> conflicting study"
    "\<forall> a. released a \<longleftrightarrow> conflicting a"
  shows "released solitude \<and> \<not> released study"
  using assms by blast

lemma a_compatible_observance_from_the_earlier_profession_survives_the_release_from_incompatible_practices:
  fixes formerlyBound compatible retained :: "'a \<Rightarrow> bool"
    and practice :: "'a"
  assumes "formerlyBound practice"
    "compatible practice"
    "\<forall> a. formerlyBound a \<longrightarrow> compatible a \<longrightarrow> retained a"
  shows "\<exists> a. formerlyBound a \<and> retained a"
  by (rule compatible_religious_observances_can_survive_an_appointment_to_episcopal_office[where formerlyBound=formerlyBound and compatible=compatible and retained=retained and practice=practice, OF assms])

lemma the_relation_of_a_particular_vow_to_a_more_inclusive_one_differs_from_the_relation_of_formation_to_its_completion:
  fixes inFormation neededLater :: "'a \<Rightarrow> bool"
    and studies sitsAsPupil :: "'a"
  assumes "inFormation studies \<and> neededLater studies"
    "inFormation sitsAsPupil \<and> \<not> neededLater sitsAsPupil"
  shows "(\<exists> a. inFormation a \<and> neededLater a) \<and> (\<exists> a. inFormation a \<and> \<not> neededLater a)"
  using assms by blast

lemma reading_and_reflection_can_remain_proper_to_the_teacher_while_the_role_of_a_pupil_ceases:
  fixes inFormation neededLater :: "'a \<Rightarrow> bool"
    and studies sitsAsPupil :: "'a"
  assumes "inFormation studies \<and> neededLater studies"
    "inFormation sitsAsPupil \<and> \<not> neededLater sitsAsPupil"
  shows "(\<exists> a. inFormation a \<and> neededLater a) \<and> (\<exists> a. inFormation a \<and> \<not> neededLater a)"
  by (rule the_relation_of_a_particular_vow_to_a_more_inclusive_one_differs_from_the_relation_of_formation_to_its_completion[where inFormation=inFormation and neededLater=neededLater and studies=studies and sitsAsPupil=sitsAsPupil, OF assms])

lemma administering_an_inheritance_for_the_church_does_not_establish_the_religious_bishops_private_ownership:
  fixes administers belongsToChurch privateTitle :: "'g \<Rightarrow> bool"
    and inheritance :: "'g"
  assumes "administers inheritance \<and> belongsToChurch inheritance"
    "\<forall> g. belongsToChurch g \<longrightarrow> \<not> privateTitle g"
  shows "administers inheritance \<and> \<not> privateTitle inheritance"
  using assms by blast

lemma a_special_concession_extending_administration_beyond_death_need_not_confer_a_private_power_of_testament:
  fixes extended administersAfter owned :: "'g \<Rightarrow> bool"
    and item :: "'g"
  assumes "extended item"
    "\<not> owned item"
    "\<forall> g. extended g \<longrightarrow> administersAfter g"
  shows "administersAfter item \<and> \<not> (\<forall> g. administersAfter g \<longrightarrow> owned g)"
  using assms by blast

lemma the_canon_requiring_a_former_monk_to_keep_his_profession_extends_to_its_compatible_obligations:
  fixes compatible retained released :: "'a \<Rightarrow> bool"
    and reading solitude :: "'a"
  assumes "compatible reading"
    "\<not> compatible solitude"
    "\<forall> a. compatible a \<longrightarrow> retained a"
    "\<forall> a. \<not> compatible a \<longrightarrow> released a"
  shows "retained reading \<and> released solitude"
  using assms by blast

end
