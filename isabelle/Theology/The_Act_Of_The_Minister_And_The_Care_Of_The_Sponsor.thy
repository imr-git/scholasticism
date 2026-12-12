theory The_Act_Of_The_Minister_And_The_Care_Of_The_Sponsor
  imports Ordinary_Office_And_Baptism_In_Necessity
begin

lemma the_rule_that_a_person_cannot_give_what_he_lacks_excludes_an_unbaptized_minister_only_on_a_particular_reading_of_giving:
  fixes minister :: "'p"
    and baptized canAdminister :: "'p \<Rightarrow> bool"
  assumes "\<not> baptized minister"
    "\<forall> p. canAdminister p \<longrightarrow> baptized p"
  shows "\<not> canAdminister minister"
  using assms by blast

lemma a_minister_can_act_in_an_outward_capacity_while_the_principal_gives_the_effect_without_the_ministers_prior_baptism:
  fixes minister :: "'p"
    and baptized intendsChurch formGiven valid :: "'p \<Rightarrow> bool"
  assumes "\<not> baptized minister"
    "intendsChurch minister"
    "formGiven minister"
    "\<forall> p. intendsChurch p \<longrightarrow> formGiven p \<longrightarrow> valid p"
  shows "\<not> (\<forall> p. valid p \<longrightarrow> baptized p)"
proof -
  have actual: "valid minister \<and> \<not> baptized minister" by (rule an_unbaptized_minister_can_act_with_the_churchs_intention_and_required_form[where minister=minister and baptized=baptized and intendsChurch=intendsChurch and formGiven=formGiven and valid=valid, OF assms(1-4)])
  from actual show ?thesis by blast
qed

lemma the_need_for_an_ecclesial_ministry_would_exclude_every_unbaptized_person_if_sacramental_membership_were_its_only_basis:
  fixes minister :: "'p"
    and member ministers :: "'p \<Rightarrow> bool"
  assumes "\<not> member minister"
    "\<forall> p. ministers p \<longrightarrow> member p"
  shows "\<not> ministers minister"
  using assms by blast

lemma intention_and_performance_can_relate_an_act_to_the_church_even_where_the_agent_lacks_sacramental_membership:
  fixes minister :: "'p"
    and member intends usesForm ecclesialAct :: "'p \<Rightarrow> bool"
  assumes "\<not> member minister"
    "intends minister \<and> usesForm minister"
    "\<forall> p. intends p \<longrightarrow> usesForm p \<longrightarrow> ecclesialAct p"
  shows "ecclesialAct minister \<and> \<not> (\<forall> p. ecclesialAct p \<longrightarrow> member p)"
  using assms by blast

lemma inability_to_receive_a_different_sacrament_would_rule_out_conferment_only_if_these_two_roles_were_ordered_without_exception:
  fixes minister :: "'p"
    and givesBaptism receivesOther :: "'p \<Rightarrow> bool"
  assumes "\<not> receivesOther minister"
    "\<forall> p. givesBaptism p \<longrightarrow> receivesOther p"
  shows "\<not> givesBaptism minister"
  using assms by blast

lemma the_emergency_concession_for_baptism_can_coexist_with_an_independent_condition_for_receiving_another_sacrament:
  fixes minister :: "'p"
    and baptized canBaptizeInNeed receivesOther :: "'p \<Rightarrow> bool"
  assumes "canBaptizeInNeed minister \<and> \<not> baptized minister"
    "\<forall> p. receivesOther p \<longrightarrow> baptized p"
  shows "\<not> (\<forall> p. canBaptizeInNeed p \<longrightarrow> receivesOther p)"
  using assms by blast

lemma the_authority_transmitted_under_isidore_locates_the_gift_in_the_spirit_although_the_human_minister_is_identified_as_a_pagan:
  fixes minister :: "'p"
    and pagan baptized ministers :: "'p \<Rightarrow> bool"
  assumes "pagan minister \<and> ministers minister"
    "\<forall> p. pagan p \<longrightarrow> \<not> baptized p"
  shows "\<exists> p. ministers p \<and> \<not> baptized p"
  using assms by blast

lemma uncertainty_about_the_ministers_status_leaves_the_papal_nonrepetition_ruling_determinate_on_the_received_form:
  fixes first second :: "'c"
    and ministerBaptized usesForm repeatNeeded :: "'c \<Rightarrow> bool"
  assumes "ministerBaptized first \<and> \<not> ministerBaptized second"
    "usesForm first \<and> usesForm second"
    "\<forall> c. usesForm c \<longrightarrow> \<not> repeatNeeded c"
  shows "(\<not> repeatNeeded first \<and> \<not> repeatNeeded second) \<and> \<not> (\<forall> c. usesForm c \<longrightarrow> ministerBaptized c)"
  using assms by blast

lemma cooperative_action_in_a_case_such_as_drawing_a_boat_does_not_generalize_without_a_principle_governing_every_kind_of_agency:
  fixes baptism :: "'a"
    and byOne byManyTogether :: "'a \<Rightarrow> bool"
  assumes "byOne baptism"
    "\<forall> a. byOne a \<longrightarrow> byManyTogether a"
  shows "byManyTogether baptism"
  using assms by blast

lemma the_rule_about_agency_through_ones_own_power_leaves_open_the_instrumental_case_of_acting_in_christs_person:
  fixes actGiven :: "'a"
    and byOne actsByOwnPower :: "'a \<Rightarrow> bool"
  assumes "byOne actGiven"
    "\<not> actsByOwnPower actGiven"
  shows "\<not> (\<forall> a. byOne a \<longrightarrow> actsByOwnPower a)"
  using assms by blast

lemma interchanging_a_plurality_of_recipients_and_a_plurality_of_agents_requires_the_roles_to_be_symmetric:
  fixes caseGiven :: "'c"
    and oneForMany manyForOne :: "'c \<Rightarrow> bool"
  assumes "oneForMany caseGiven"
    "\<forall> c. oneForMany c \<longrightarrow> manyForOne c"
  shows "manyForOne caseGiven"
  using assms by blast

lemma several_recipients_can_each_receive_a_single_baptism_from_one_principal_without_interchanging_their_role_with_that_of_minister:
  fixes first second :: "'p"
    and oneMinister :: "'m"
    and receivedFrom :: "'p \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "receivedFrom first oneMinister \<and> receivedFrom second oneMinister"
  shows "\<not> (\<forall> x y m. receivedFrom x m \<longrightarrow> receivedFrom y m \<longrightarrow> x = y)"
  using assms by blast

lemma urgency_would_validate_a_split_ministry_if_the_required_actions_could_be_combined_without_a_common_agent:
  fixes speaks washes completes :: "'p \<Rightarrow> bool"
  assumes "\<exists> p. speaks p"
    "\<exists> p. washes p"
    "(\<exists> p. speaks p) \<longrightarrow> (\<exists> p. washes p) \<longrightarrow> (\<exists> p. completes p)"
  shows "\<exists> p. completes p"
  using assms by blast

lemma the_distinct_acts_of_speaking_and_washing_do_not_complete_either_ministers_baptism_when_they_are_apportioned:
  fixes speaker washer :: "'p"
    and saysWords washes completes :: "'p \<Rightarrow> bool"
  assumes "saysWords speaker \<and> \<not> washes speaker"
    "washes washer \<and> \<not> saysWords washer"
    "\<forall> p. completes p \<longrightarrow> saysWords p \<and> washes p"
  shows "(\<not> completes speaker \<and> \<not> completes washer) \<and> (\<exists> p. saysWords p) \<and> (\<exists> p. washes p)"
  by (rule a_division_of_washing_and_speaking_between_two_agents_does_not_supply_a_single_agent_performing_both[where speaker=speaker and washer=washer and saysWords=saysWords and washes=washes and completes=completes, OF assms(1-3)])

lemma the_inference_from_two_ministers_to_two_principal_baptizers_fails_when_both_are_instruments_of_the_same_christ:
  fixes first second :: "'p"
    and christ :: "'c"
    and principal :: "'p \<Rightarrow> 'c"
  assumes "first \<noteq> second"
    "principal first = christ"
    "principal second = christ"
  shows "first \<noteq> second \<and> principal first = principal second"
  by (rule two_external_ministers_need_not_imply_two_principal_baptizers[where first=first and second=second and principal=principal and christ=christ, OF assms(1-3)])

lemma the_greek_passive_disproves_rejection_by_verbal_dissimilarity_alone_while_joint_intention_remains_a_separate_question:
  fixes greek plural :: "'f"
    and unlikeLatin jointIntention valid :: "'f \<Rightarrow> bool"
  assumes "unlikeLatin greek \<and> valid greek"
    "jointIntention plural"
    "\<forall> f. jointIntention f \<longrightarrow> \<not> valid f"
  shows "(\<not> (\<forall> f. unlikeLatin f \<longrightarrow> \<not> valid f)) \<and> \<not> valid plural"
  using assms by blast

lemma requiring_every_feature_of_disciples_baptism_to_be_displayed_in_christs_own_would_exclude_a_sponsor:
  fixes christ disciple :: "'p"
    and needsSponsor :: "'p \<Rightarrow> bool"
  assumes "\<not> needsSponsor christ"
    "\<forall> p. needsSponsor p \<longrightarrow> needsSponsor christ"
  shows "\<not> needsSponsor disciple"
  using assms by blast

lemma christs_purpose_in_his_baptism_differs_from_a_novices_need_for_spiritual_formation:
  fixes christ novice :: "'p"
    and entersAsNovice needsFormation :: "'p \<Rightarrow> bool"
  assumes "\<not> entersAsNovice christ \<and> entersAsNovice novice"
    "\<forall> p. entersAsNovice p \<longrightarrow> needsFormation p"
  shows "christ \<noteq> novice \<and> needsFormation novice"
  using assms by blast

lemma accounting_for_the_sources_of_birth_would_exhaust_baptismal_roles_only_if_no_distinct_office_of_nurture_were_needed:
  fixes sponsor :: "'r"
    and causesBirth neededForCare :: "'r \<Rightarrow> bool"
  assumes "\<not> causesBirth sponsor"
    "\<forall> r. neededForCare r \<longrightarrow> causesBirth r"
  shows "\<not> neededForCare sponsor"
  using assms by blast

lemma the_role_of_a_sponsor_in_subsequent_nurture_does_not_make_sponsorship_a_condition_of_the_sacrament:
  fixes urgent :: "'r"
    and valid hasSponsor :: "'r \<Rightarrow> bool"
  assumes "valid urgent \<and> \<not> hasSponsor urgent"
  shows "\<not> (\<forall> r. valid r \<longrightarrow> hasSponsor r)"
  using assms by blast

lemma an_adults_physical_ability_to_leave_the_font_rules_out_the_sponsor_only_if_physical_support_exhausts_the_role:
  fixes adult :: "'p"
    and physicallyDependent needsGuidance :: "'p \<Rightarrow> bool"
  assumes "\<not> physicallyDependent adult"
    "\<forall> p. needsGuidance p \<longrightarrow> physicallyDependent p"
  shows "\<not> needsGuidance adult"
  using assms by blast

lemma a_physically_independent_adult_can_still_be_a_beginner_in_the_life_of_faith:
  fixes adult :: "'p"
    and newlyRegenerated needsInstruction requiresSponsor physicallyDependent :: "'p \<Rightarrow> bool"
  assumes "newlyRegenerated adult"
    "\<forall> p. newlyRegenerated p \<longrightarrow> needsInstruction p"
    "\<forall> p. needsInstruction p \<longrightarrow> requiresSponsor p"
    "\<not> physicallyDependent adult"
  shows "requiresSponsor adult \<and> \<not> (\<forall> p. requiresSponsor p \<longrightarrow> physicallyDependent p)"
proof -
  have guide: "requiresSponsor adult" by (rule spiritual_regeneration_introduces_a_need_for_teaching_after_the_washing[where child=adult and newlyRegenerated=newlyRegenerated and needsInstruction=needsInstruction and requiresSponsor=requiresSponsor, OF assms(1-3)])
  from guide assms(4) show ?thesis by blast
qed

lemma dionysiuss_hand_over_to_a_guide_distinguishes_the_task_of_guidance_from_the_priests_act_of_delivery:
  fixes priest guide novice :: "'p"
    and entrusts :: "'p \<Rightarrow> 'p \<Rightarrow> 'p \<Rightarrow> bool"
    and guides :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "entrusts priest novice guide"
    "\<forall> p n g. entrusts p n g \<longrightarrow> guides g n"
  shows "guides guide novice"
  using assms by blast

lemma admission_of_a_sponsor_without_special_learning_would_disprove_an_obligation_to_instruct_only_if_every_sponsor_needed_this_learning:
  fixes sponsor :: "'p"
    and learned owesCare :: "'p \<Rightarrow> bool"
  assumes "\<not> learned sponsor"
    "\<forall> p. owesCare p \<longrightarrow> learned p"
  shows "\<not> owesCare sponsor"
  using assms by blast

lemma an_unbaptized_person_can_minister_in_necessity_without_being_eligible_to_serve_as_sponsor:
  fixes minister :: "'p"
    and baptized canMinister canSponsor :: "'p \<Rightarrow> bool"
  assumes "canMinister minister \<and> \<not> baptized minister"
    "\<forall> p. canSponsor p \<longrightarrow> baptized p"
  shows "canMinister minister \<and> \<not> canSponsor minister"
  using assms by blast

lemma the_fathers_ordinary_role_in_discipline_would_make_him_the_necessary_sponsor_only_if_every_kind_of_instruction_belonged_to_him:
  fixes father :: "'p"
    and furnishesFamilyDiscipline shouldSponsor :: "'p \<Rightarrow> bool"
  assumes "furnishesFamilyDiscipline father"
    "\<forall> p. furnishesFamilyDiscipline p \<longrightarrow> shouldSponsor p"
  shows "shouldSponsor father"
  using assms by blast

lemma the_ordinary_distinction_between_spiritual_and_natural_parenthood_allows_a_stated_exception_of_necessity:
  fixes routine :: "'c"
    and necessary sameParent :: "'c \<Rightarrow> bool"
  assumes "\<forall> c. sameParent c \<longrightarrow> necessary c"
    "\<not> necessary routine"
  shows "\<not> sameParent routine"
  using assms by blast

lemma a_greater_number_of_helpers_entails_more_principal_sponsors_only_if_help_and_governing_charge_are_equivalent:
  fixes assistant :: "'p"
    and canHelp principalSponsor :: "'p \<Rightarrow> bool"
  assumes "canHelp assistant"
    "\<forall> p. canHelp p \<longrightarrow> principalSponsor p"
  shows "principalSponsor assistant"
  using assms by blast

lemma one_principal_sponsor_can_direct_formation_while_another_person_genuinely_assists:
  fixes guide helper :: "'p"
    and principal assists :: "'p \<Rightarrow> bool"
  assumes "principal guide"
    "assists helper"
    "\<forall> x y. principal x \<longrightarrow> principal y \<longrightarrow> x = y"
    "helper \<noteq> guide"
  shows "principal guide \<and> assists helper \<and> \<not> principal helper"
  using assms by blast

lemma the_sponsors_suretyship_entails_a_real_obligation_of_care_without_making_the_diligent_sponsor_liable_for_every_later_breach:
  fixes child sponsor :: "'p"
    and answersFor mustCare diligent owesPledge breaches answerable :: "'p \<Rightarrow> bool"
  assumes "answersFor sponsor"
    "\<forall> p. answersFor p \<longrightarrow> mustCare p"
    "diligent sponsor"
    "\<forall> p. answersFor p \<longrightarrow> diligent p \<longrightarrow> \<not> answerable p"
    "owesPledge child"
    "breaches child"
    "\<forall> p. owesPledge p \<longrightarrow> breaches p \<longrightarrow> answerable p"
  shows "(mustCare sponsor \<and> \<not> answerable sponsor) \<and> answerable child \<and> sponsor \<noteq> child \<and> \<not> (\<forall> p. mustCare p \<longrightarrow> answerable p)"
  by (rule the_baptismal_pledge_binds_the_grown_child_and_leaves_the_diligent_sponsor_with_a_different_duty[where child=child and sponsor=sponsor and answersFor=answersFor and mustCare=mustCare and diligent=diligent and owesPledge=owesPledge and breaches=breaches and answerableForBreach=answerable, OF assms(1-7)])

end
