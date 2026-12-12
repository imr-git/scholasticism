theory The_Distinct_Agents_And_Epistemic_Conditions_In_The_Accounts
  imports Moral_Ignorance Direct_Agency_Obedience_And_The_Meaning_Of_Handing_Over
begin

lemma minimizing_the_number_of_participants_would_favor_excluding_additional_actors_if_that_were_the_only_consideration:
  fixes early expanded :: "'p \<Rightarrow> bool"
    and extra :: "'p"
  assumes "\<forall> p. early p \<longrightarrow> expanded p"
    "expanded extra \<and> \<not> early extra"
  shows "(\<forall> p. early p \<longrightarrow> expanded p) \<and> \<not> (\<forall> p. expanded p \<longrightarrow> early p)"
  using assms by blast

lemma a_petition_for_persecutors_as_such_can_include_beneficiaries_from_more_than_one_people:
  fixes one another :: "'p"
    and origin :: "'p \<Rightarrow> 'g"
    and involved prayedFor :: "'p \<Rightarrow> bool"
  assumes "involved one \<and> involved another"
    "origin one \<noteq> origin another"
    "\<forall> p. involved p \<longrightarrow> prayedFor p"
  shows "(prayedFor one \<and> prayedFor another) \<and> \<not> (\<forall> p q. prayedFor p \<longrightarrow> prayedFor q \<longrightarrow> origin p = origin q)"
  using assms by blast

lemma limiting_the_earlier_ritual_officiants_does_not_by_itself_identify_every_later_participant_as_an_officiant:
  fixes actor :: "'p"
    and eligibleOfficiant laterParticipant :: "'p \<Rightarrow> bool"
  assumes "\<not> eligibleOfficiant actor"
    "\<forall> p. laterParticipant p \<longrightarrow> eligibleOfficiant p"
  shows "\<not> laterParticipant actor"
  using assms by blast

lemma the_act_of_sacrificial_self_offering_and_a_wrongful_act_directed_at_the_sufferer_have_different_moral_subjects:
  fixes christ other :: "'p"
    and passion :: "'e"
    and actsAt offersFromCharity :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "offersFromCharity christ passion"
    "actsAt other passion"
    "\<not> offersFromCharity other passion"
  shows "christ \<noteq> other \<and> \<not> (\<forall> p. actsAt p passion \<longrightarrow> offersFromCharity p passion)"
  using assms by metis

lemma a_penalty_in_a_norm_and_authority_to_impose_it_at_a_given_time_are_distinct_requirements:
  fixes forum :: "'c"
    and penaltyInText currentlyAuthorized :: "'c \<Rightarrow> bool"
  assumes "penaltyInText forum"
    "\<not> currentlyAuthorized forum"
  shows "\<not> (\<forall> c. penaltyInText c \<longrightarrow> currentlyAuthorized c)"
  using assms by blast

lemma retaining_a_rule_in_a_legal_text_is_compatible_with_a_restriction_on_the_forums_current_jurisdiction:
  fixes localForum :: "'c"
    and inheritedRule authorityRestricted mayExercise :: "'c \<Rightarrow> bool"
  assumes "inheritedRule localForum"
    "authorityRestricted localForum"
    "\<forall> c. authorityRestricted c \<longrightarrow> \<not> mayExercise c"
  shows "(inheritedRule localForum \<and> \<not> mayExercise localForum) \<and> \<not> (\<forall> c. inheritedRule c \<longrightarrow> mayExercise c)"
  using assms by blast

lemma matthews_prediction_distinguishes_the_recipients_of_the_handover_from_those_delivering:
  fixes first second :: "'p"
    and deliversTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and gentile :: "'p \<Rightarrow> bool"
  assumes "deliversTo first second"
    "gentile second"
  shows "\<exists> p q. deliversTo p q \<and> gentile q"
  using assms by blast

lemma recognition_of_the_heir_in_the_vineyard_parable_is_an_attribution_to_its_tenants:
  fixes tenant :: "'p"
    and identifiesHeir recognizesPromisedOne :: "'p \<Rightarrow> bool"
  assumes "identifiesHeir tenant"
    "\<forall> p. identifiesHeir p \<longrightarrow> recognizesPromisedOne p"
  shows "\<exists> p. identifiesHeir p \<and> recognizesPromisedOne p"
  using assms by blast

lemma the_title_son_may_be_attested_by_signs_without_the_observer_assenting_to_natural_sonship:
  fixes hearer :: "'p"
    and hasSigns assents knowsNaturalSonship :: "'p \<Rightarrow> bool"
  assumes "hasSigns hearer"
    "\<not> assents hearer"
    "\<forall> p. knowsNaturalSonship p \<longrightarrow> assents p"
  shows "(hasSigns hearer \<and> \<not> knowsNaturalSonship hearer) \<and> \<not> (\<forall> p. hasSigns p \<longrightarrow> knowsNaturalSonship p)"
  using assms by blast

lemma johns_statement_about_seeing_would_imply_knowledge_of_a_named_truth_only_if_the_objects_coincided:
  fixes witness :: "'p"
    and seesWorks knowsSonship :: "'p \<Rightarrow> bool"
  assumes "seesWorks witness"
    "\<forall> p. seesWorks p \<longrightarrow> knowsSonship p"
  shows "knowsSonship witness"
  using assms by blast

lemma seeing_a_work_and_rejecting_its_significance_can_coexist_under_the_reading_of_john:
  fixes observer :: "'p"
    and seesWorks refusesAssent assents :: "'p \<Rightarrow> bool"
  assumes "seesWorks observer"
    "refusesAssent observer"
    "\<forall> p. refusesAssent p \<longrightarrow> \<not> assents p"
  shows "(seesWorks observer \<and> \<not> assents observer) \<and> \<not> (\<forall> p. seesWorks p \<longrightarrow> assents p)"
  using assms by blast

lemma inferring_actual_knowledge_from_punishability_requires_an_unrestricted_excuse_for_ignorance:
  fixes actor :: "'p"
    and ignorant responsible :: "'p \<Rightarrow> bool"
  assumes "responsible actor"
    "\<forall> p. ignorant p \<longrightarrow> \<not> responsible p"
  shows "\<not> ignorant actor"
  using assms by blast

lemma the_choice_to_avoid_knowing_removes_a_condition_of_mitigation_by_ignorance:
  fixes act :: "'a"
    and choosesIgnorance diminishedWill mitigated :: "'a \<Rightarrow> bool"
  assumes "choosesIgnorance act"
    "\<forall> a. choosesIgnorance a \<longrightarrow> \<not> diminishedWill a"
    "\<forall> a. mitigated a \<longrightarrow> diminishedWill a"
  shows "choosesIgnorance act \<and> \<not> mitigated act"
proof -
  have result: "\<not> mitigated act" by (rule sought_ignorance_does_not_mitigate_as_an_involuntary_defect[where choosesIgnorance=choosesIgnorance and diminishedWill=diminishedWill and mitigatedByIgnorance=mitigated and a=act, OF assms(1-3)])
  with assms(1) show ?thesis by blast
qed

lemma pauls_counterfactual_and_the_reported_act_exclude_one_specified_kind_of_knowledge:
  fixes actor :: "'p"
    and recognizedLordOfGlory participated :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. recognizedLordOfGlory p \<longrightarrow> \<not> participated p"
    "participated actor"
  shows "\<not> recognizedLordOfGlory actor"
  using assms by blast

lemma a_prayer_invoking_an_excuse_for_a_person_would_preclude_the_unmitigated_verdict_on_the_proposed_rule:
  fixes recipient :: "'p"
    and excused unmitigated :: "'p \<Rightarrow> bool"
  assumes "excused recipient"
    "\<forall> p. excused p \<longrightarrow> \<not> unmitigated p"
  shows "\<not> unmitigated recipient"
  using assms by blast

lemma limiting_a_claim_of_mitigating_ignorance_to_some_agents_blocks_its_extension_to_all_agents:
  fixes first second :: "'p"
    and participated excused soughtIgnorance :: "'p \<Rightarrow> bool"
  assumes "participated first \<and> excused first"
    "participated second \<and> soughtIgnorance second"
    "\<forall> p. soughtIgnorance p \<longrightarrow> \<not> excused p"
  shows "(\<exists> p. participated p \<and> excused p) \<and> \<not> (\<forall> p. participated p \<longrightarrow> excused p)"
  using assms by blast

lemma the_comparative_word_in_john_19_does_not_name_judas_without_an_identification_of_the_immediate_agent:
  fixes named judas pilate :: "'p"
    and greater :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "greater named pilate"
    "named = judas"
  shows "greater judas pilate"
  using assms by simp

lemma the_person_who_hands_someone_to_an_intermediary_need_not_be_the_direct_donor_to_the_final_recipient:
  fixes first followingAct :: "'a"
    and leaders pilate :: "'p"
    and recipient :: "'a \<Rightarrow> 'p"
  assumes "recipient first = leaders"
    "recipient followingAct = pilate"
    "leaders \<noteq> pilate"
  shows "first \<noteq> followingAct"
  using assms by metis

lemma consent_to_the_event_would_exclude_an_injustice_only_if_it_were_consent_to_the_agents_wrongful_act:
  fixes event :: "'a"
    and acceptsEvent consentsToWrong suffersInjustice :: "'a \<Rightarrow> bool"
  assumes "acceptsEvent event"
    "\<forall> a. acceptsEvent a \<longrightarrow> consentsToWrong a"
    "\<forall> a. consentsToWrong a \<longrightarrow> \<not> suffersInjustice a"
  shows "\<not> suffersInjustice event"
  using assms by blast

lemma willing_the_redemptive_event_does_not_consist_in_consent_to_the_wrongful_act_that_produces_it:
  fixes passion wrong :: "'a"
    and occurs wills prevents authors permits :: "'a \<Rightarrow> bool"
  assumes "wills passion"
    "occurs wrong"
    "\<not> authors wrong"
    "\<forall> a. wills a \<longrightarrow> authors a"
    "\<forall> a. prevents a \<longrightarrow> \<not> occurs a"
    "permits wrong"
  shows "(wills passion \<and> \<not> wills wrong) \<and> passion \<noteq> wrong"
proof -
  have master: "wills passion \<and> \<not> wills wrong \<and> passion \<noteq> wrong" by (rule willing_the_redemptive_passion_does_not_include_willing_the_culpable_act[where passion=passion and fault=wrong and occurs=occurs and positiveWill=wills and prevents=prevents and authors=authors and permits=permits, OF assms(1-6)])
  then show ?thesis by blast
qed

lemma the_comparison_ascribed_to_chrysostom_uses_the_dignity_of_the_person_as_its_ground:
  fixes first followingAct :: "'a"
    and one other :: "'p"
    and against :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
    and rankedAbove :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and graverInObject :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "against first one \<and> against followingAct other"
    "rankedAbove one other"
    "\<forall> a b p q. against a p \<longrightarrow> against b q \<longrightarrow> rankedAbove p q \<longrightarrow> graverInObject a b"
  shows "graverInObject first followingAct"
  using assms by blast

end
