theory The_Recipients_Intention_Faith_And_The_Churchs_Profession
  imports The_Timing_Of_Baptism_And_The_Dispositions_Of_Adult_Candidates
begin

lemma treating_every_recipient_as_a_merely_passive_subject_would_remove_a_condition_on_voluntary_reception:
  fixes adult :: "'p"
    and receives requiresIntent :: "'p \<Rightarrow> bool"
  assumes "receives adult"
    "\<forall> p. receives p \<longrightarrow> \<not> requiresIntent p"
  shows "\<not> requiresIntent adult"
  using assms by blast

lemma reception_of_another_agents_gift_can_call_for_consent_of_the_person_receiving_it:
  fixes adult :: "'p"
    and receives voluntaryReception intends :: "'p \<Rightarrow> bool"
  assumes "receives adult \<and> voluntaryReception adult"
    "\<forall> p. voluntaryReception p \<longrightarrow> intends p"
  shows "receives adult \<and> intends adult"
  using assms by blast

lemma an_unobserved_intention_would_make_repetition_available_to_everyone_only_if_doubt_were_equated_with_an_established_defect:
  fixes candidate :: "'p"
    and unverified establishedMissing repeatUnconditionally :: "'p \<Rightarrow> bool"
  assumes "unverified candidate"
    "\<forall> p. unverified p \<longrightarrow> establishedMissing p"
    "\<forall> p. establishedMissing p \<longrightarrow> repeatUnconditionally p"
  shows "repeatUnconditionally candidate"
  using assms by blast

lemma uncertainty_about_the_adults_intention_calls_for_the_conditional_form_already_distinguished_from_unconditional_repetition:
  fixes previouslyBaptized giveNow :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. giveNow p \<longleftrightarrow> \<not> previouslyBaptized p"
  shows "(\<forall> p. previouslyBaptized p \<longrightarrow> \<not> giveNow p) \<and> (\<forall> p. \<not> previouslyBaptized p \<longrightarrow> giveNow p)"
  by (rule the_two_branches_of_the_conditional_form_avoid_repetition_whatever_the_truth_of_the_uncertain_history[where previouslyBaptized=previouslyBaptized and giveNow=giveNow, OF assms(1)])

lemma the_involuntary_origin_of_an_inherited_fault_does_not_set_the_mode_of_every_remedy_unless_origin_and_cure_are_required_to_match:
  fixes inherited :: "'c"
    and incurredWithoutChoice curedWithoutIntention :: "'c \<Rightarrow> bool"
  assumes "incurredWithoutChoice inherited"
    "\<forall> c. incurredWithoutChoice c \<longrightarrow> curedWithoutIntention c"
  shows "curedWithoutIntention inherited"
  using assms by blast

lemma voluntarily_committed_faults_prevent_restricting_every_fault_addressed_in_baptism_to_the_involuntary_inherited_case:
  fixes actual :: "'f"
    and addressed voluntary :: "'f \<Rightarrow> bool"
  assumes "addressed actual \<and> voluntary actual"
  shows "\<not> (\<forall> f. addressed f \<longrightarrow> \<not> voluntary f)"
  using assms by blast

lemma the_ritual_petition_expresses_the_adults_intention_whose_object_is_the_reception_of_baptism:
  fixes candidate :: "'p"
    and sincerelyAsks intends :: "'p \<Rightarrow> bool"
  assumes "sincerelyAsks candidate"
    "\<forall> p. sincerelyAsks p \<longrightarrow> intends p"
  shows "\<exists> p. sincerelyAsks p \<and> intends p"
  using assms by blast

lemma the_salvation_clause_in_mark_sixteen_would_make_faith_a_condition_of_receiving_the_mark_if_every_mark_already_entailed_salvation:
  fixes receivesMark saved rightFaith :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. receivesMark p \<longrightarrow> saved p"
    "\<forall> p. saved p \<longrightarrow> rightFaith p"
  shows "\<forall> p. receivesMark p \<longrightarrow> rightFaith p"
  using assms by blast

lemma a_case_with_character_and_without_saving_fruit_preserves_the_distinction_in_the_promise_of_mark_sixteen:
  fixes candidate :: "'p"
    and receivesCharacter rightFaith receivesGrace :: "'p \<Rightarrow> bool"
  assumes "receivesCharacter candidate"
    "\<not> rightFaith candidate"
    "\<forall> p. receivesGrace p \<longrightarrow> rightFaith p"
  shows "receivesCharacter candidate \<and> \<not> receivesGrace candidate"
  by (rule baptismal_character_and_grace_have_different_recipient_conditions[where candidate=candidate and receivesCharacter=receivesCharacter and rightFaith=rightFaith and receivesGrace=receivesGrace, OF assms(1-3)])

lemma the_purpose_of_asking_about_faith_cannot_by_itself_fix_whether_the_question_serves_validity_or_saving_fruit:
  fixes questionGiven :: "'q"
    and purposeful addressesValidity addressesFruit :: "'q \<Rightarrow> bool"
  assumes "purposeful questionGiven"
    "\<forall> q. purposeful q \<longrightarrow> addressesValidity q \<or> addressesFruit q"
    "\<not> addressesFruit questionGiven"
  shows "addressesValidity questionGiven"
  using assms by blast

lemma aiming_at_remission_gives_the_question_about_faith_a_purpose_even_if_reception_outside_ecclesial_communion_can_lack_saving_fruit:
  fixes candidate :: "'p"
    and receivedSign hasFaith receivesFruit :: "'p \<Rightarrow> bool"
  assumes "receivedSign candidate \<and> \<not> hasFaith candidate"
    "\<forall> p. receivesFruit p \<longrightarrow> hasFaith p"
  shows "receivedSign candidate \<and> \<not> receivesFruit candidate"
  using assms by blast

lemma requiring_intention_implies_right_belief_about_every_article_only_if_intending_the_rite_requires_complete_doctrinal_accuracy:
  fixes receives intends rightOnAll :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. receives p \<longrightarrow> intends p"
    "\<forall> p. intends p \<longrightarrow> rightOnAll p"
  shows "\<forall> p. receives p \<longrightarrow> rightOnAll p"
  using assms by blast

lemma a_general_intention_to_receive_what_christ_instituted_can_persist_despite_error_about_the_rite:
  fixes candidate :: "'p"
    and generalIntention correctAccount intends :: "'p \<Rightarrow> bool"
  assumes "generalIntention candidate \<and> \<not> correctAccount candidate"
    "\<forall> p. generalIntention p \<longrightarrow> intends p"
  shows "intends candidate \<and> \<not> (\<forall> p. intends p \<longrightarrow> correctAccount p)"
  using assms by blast

lemma the_rule_against_admitting_a_persistently_unwilling_candidate_concerns_administration_before_it_concerns_an_alleged_invalidity:
  fixes candidate :: "'p"
    and refusesChange shouldAdmit :: "'p \<Rightarrow> bool"
  assumes "refusesChange candidate"
    "\<forall> p. refusesChange p \<longrightarrow> \<not> shouldAdmit p"
  shows "\<not> shouldAdmit candidate"
  using assms by blast

lemma a_ministers_duty_to_withhold_and_the_possibility_of_receiving_the_mark_are_distinct_judgments_about_one_case:
  fixes candidate :: "'p"
    and shouldAdmit receivesMark receivesFruit :: "'p \<Rightarrow> bool"
  assumes "\<not> shouldAdmit candidate \<and> receivesMark candidate \<and> \<not> receivesFruit candidate"
  shows "\<not> (\<forall> p. receivesMark p \<longrightarrow> shouldAdmit p) \<and> \<not> (\<forall> p. receivesMark p \<longrightarrow> receivesFruit p)"
  using assms by blast

lemma gregorys_reconciliation_of_a_person_previously_baptized_outside_communion_presupposes_a_real_baptism_before_reconciliation:
  fixes returning :: "'p"
    and baptized recognizedUponReturn previouslyRight :: "'p \<Rightarrow> bool"
  assumes "recognizedUponReturn returning \<and> \<not> previouslyRight returning"
    "\<forall> p. recognizedUponReturn p \<longrightarrow> baptized p"
  shows "baptized returning \<and> \<not> (\<forall> p. baptized p \<longrightarrow> previouslyRight p)"
  using assms by blast

lemma the_adult_intention_requirement_would_exclude_an_infant_if_it_applied_identically_before_the_use_of_choice:
  fixes infant :: "'p"
    and personallyIntends canReceive :: "'p \<Rightarrow> bool"
  assumes "\<not> personallyIntends infant"
    "\<forall> p. canReceive p \<longrightarrow> personallyIntends p"
  shows "\<not> canReceive infant"
  using assms by blast

lemma a_child_can_be_called_faithful_through_the_churchs_profession_without_a_present_personal_act:
  fixes child :: "'p"
    and signOfFaith calledFaithful actualBelief :: "'p \<Rightarrow> bool"
  assumes "signOfFaith child"
    "\<not> actualBelief child"
    "\<forall> p. signOfFaith p \<longrightarrow> calledFaithful p"
  shows "calledFaithful child \<and> \<not> (\<forall> p. calledFaithful p \<longrightarrow> actualBelief p)"
  by (rule a_profession_for_an_infant_can_be_true_in_a_sacramental_sense_without_a_present_act_of_belief[where child=child and signOfFaith=signOfFaith and calledFaithful=calledFaithful and actualBelief=actualBelief, OF assms(1-3)])

lemma the_parents_unbelief_would_block_the_childs_reception_if_the_parents_private_faith_were_the_only_possible_faith_of_presentation:
  fixes infant :: "'p"
    and consents parentsBelieve canReceive :: "'p \<Rightarrow> bool"
  assumes "\<not> consents infant"
    "\<not> parentsBelieve infant"
    "\<forall> p. canReceive p \<longrightarrow> consents p \<or> parentsBelieve p"
  shows "\<not> canReceive infant"
  using assms by blast

lemma presentation_by_the_whole_church_distinguishes_the_parents_unbelief_from_the_infants_own_unconsented_fault:
  fixes child :: "'p"
    and presentedInChurchFaith consentsToParentsAct bearsItsFault :: "'p \<Rightarrow> bool"
  assumes "presentedInChurchFaith child \<and> \<not> consentsToParentsAct child"
    "\<forall> p. bearsItsFault p \<longrightarrow> consentsToParentsAct p"
  shows "presentedInChurchFaith child \<and> \<not> bearsItsFault child"
  using assms by blast

lemma reading_the_question_of_a_good_conscience_as_a_present_intelligent_answer_by_each_recipient_would_exclude_infants:
  fixes infant :: "'p"
    and presentlyAnswers eligible :: "'p \<Rightarrow> bool"
  assumes "\<not> presentlyAnswers infant"
    "\<forall> p. eligible p \<longrightarrow> presentlyAnswers p"
  shows "\<not> eligible infant"
  using assms by blast

lemma profession_made_for_the_child_and_a_habituated_good_in_the_child_have_distinct_bearers_and_modes:
  fixes sponsor child :: "'p"
    and answers habitOfGoodness :: "'p \<Rightarrow> bool"
  assumes "answers sponsor"
    "\<not> answers child \<and> habitOfGoodness child"
  shows "sponsor \<noteq> child \<and> (habitOfGoodness child \<and> \<not> answers child)"
  using assms by blast

lemma dionysiuss_report_of_apostolic_admission_of_infants_gives_an_exception_to_requiring_a_personal_profession_from_every_recipient:
  fixes infant :: "'p"
    and churchFaith personallyProfesses member :: "'p \<Rightarrow> bool"
  assumes "churchFaith infant"
    "\<not> personallyProfesses infant"
    "\<forall> p. churchFaith p \<longrightarrow> member p"
  shows "member infant \<and> \<not> personallyProfesses infant"
  by (rule membership_in_christ_can_be_attributed_to_an_infant_without_a_personal_act_of_faith[where infant=infant and baptizedInChurchFaith=churchFaith and personallyProfesses=personallyProfesses and memberOfChrist=member, OF assms(1-3)])

end
