theory The_Eternal_Measure_The_Written_Heart_And_The_Two_Covenants
  imports Lombard_Oath_Obligation_And_Grace_Arguments Aquinas_FourOrdersForAppropriatingTheCommonPerfections Revealed_Direction_The_Two_Testaments_And_The_Law_Of_The_Members
begin

lemma one_unchanging_condition_for_electing_magistrates_can_justify_opposite_dispositions_at_two_times:
  fixes earlier later :: "'t"
    and putsPublicFirst venal mayElect :: "'t \<Rightarrow> bool"
  assumes "putsPublicFirst earlier"
    "venal later"
    "\<forall> t. venal t \<longrightarrow> \<not> putsPublicFirst t"
    "\<forall> t. mayElect t \<longleftrightarrow> putsPublicFirst t"
  shows "(mayElect earlier \<and> \<not> mayElect later) \<and> earlier \<noteq> later \<and> \<not> (\<forall> s t. mayElect s \<longleftrightarrow> mayElect t)"
  using assms by blast

lemma divine_enrollment_can_be_understood_without_a_created_scribe_while_the_enrolled_person_reads_at_a_created_time:
  fixes person :: "'p"
    and encounter :: "'t"
    and chosen selected retained enrolled ink writer :: "'p \<Rightarrow> bool"
    and reads :: "'p \<Rightarrow> 't \<Rightarrow> bool"
    and hasBeginning :: "'t \<Rightarrow> bool"
  assumes "chosen person"
    "\<forall> p. chosen p \<longrightarrow> selected p"
    "\<forall> p. selected p \<longrightarrow> retained p"
    "\<forall> p. retained p \<longrightarrow> enrolled p"
    "\<not> ink person"
    "\<forall> p. writer p \<longrightarrow> ink p"
    "reads person encounter"
    "\<forall> p t. reads p t \<longrightarrow> hasBeginning t"
  shows "(enrolled person \<and> \<not> writer person) \<and> (reads person encounter \<and> hasBeginning encounter) \<and> \<not> (\<forall> p. enrolled p \<longrightarrow> writer p)"
proof -
 note h = the_book_of_life_names_knowledge_of_the_elect_without_requiring_an_external_scribe[where person=person and chosen=chosen and selected=selected and retained=retained and enrolled=enrolled and ink=ink and byWriter=writer, OF assms(1-6)]
 from h assms(7,8) show ?thesis by blast
qed

lemma a_prayer_to_raise_the_light_of_the_divine_face_does_not_by_its_grammatical_form_assert_the_existing_imprint_marked_by_the_greek_and_gallican_texts:
  fixes earlier firstGift :: "'r"
    and requestsLight bearsMark :: "'r \<Rightarrow> bool"
  assumes "requestsLight earlier \<and> requestsLight firstGift"
    "bearsMark earlier \<and> \<not> bearsMark firstGift"
  shows "(requestsLight earlier \<and> bearsMark earlier) \<and> (requestsLight firstGift \<and> \<not> bearsMark firstGift) \<and> earlier \<noteq> firstGift \<and> \<not> (\<forall> r. requestsLight r \<longrightarrow> bearsMark r)"
  using assms by blast

lemma the_witness_of_conscience_in_romans_supplies_a_judgment_even_where_the_written_code_is_absent_and_the_act_opposes_it:
  fixes hearer :: "'p"
    and forbidden :: "'a"
    and hasWritten :: "'p \<Rightarrow> bool"
    and judgesWrong chooses bearsWitness fulfillsNorm :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "\<not> hasWritten hearer"
    "judgesWrong hearer forbidden"
    "chooses hearer forbidden"
    "\<forall> p a. judgesWrong p a \<longrightarrow> chooses p a \<longrightarrow> bearsWitness p a"
    "\<forall> p a. judgesWrong p a \<longrightarrow> chooses p a \<longrightarrow> \<not> fulfillsNorm p a"
  shows "(\<not> hasWritten hearer \<and> bearsWitness hearer forbidden \<and> \<not> fulfillsNorm hearer forbidden) \<and> \<not> (\<forall> p a. bearsWitness p a \<longrightarrow> hasWritten p) \<and> \<not> (\<forall> p a. judgesWrong p a \<longrightarrow> fulfillsNorm p a)"
  using assms by blast

lemma natural_origin_and_natural_completion_are_distinct_claims_in_the_two_readings_of_ciceros_sequence:
  fixes principle determination :: "'n"
    and fromNature completeByNature needsSpecification recognized :: "'n \<Rightarrow> bool"
  assumes "fromNature principle \<and> fromNature determination"
    "completeByNature principle"
    "needsSpecification determination \<and> recognized determination"
    "\<forall> n. needsSpecification n \<longrightarrow> \<not> completeByNature n"
  shows "(fromNature principle \<and> completeByNature principle) \<and> (fromNature determination \<and> recognized determination \<and> \<not> completeByNature determination) \<and> principle \<noteq> determination \<and> \<not> (\<forall> n. fromNature n \<longrightarrow> completeByNature n)"
  using assms by blast

lemma putting_forward_a_practice_and_its_approval_through_usage_are_distinct_tests_before_legislative_sanction:
  fixes adopted rejected :: "'r"
    and putForward approved sanctioned :: "'r \<Rightarrow> bool"
  assumes "putForward adopted \<and> putForward rejected"
    "approved adopted \<and> \<not> approved rejected"
    "sanctioned adopted"
    "\<forall> r. sanctioned r \<longrightarrow> approved r"
  shows "(putForward adopted \<and> approved adopted \<and> sanctioned adopted) \<and> (putForward rejected \<and> \<not> sanctioned rejected) \<and> adopted \<noteq> rejected \<and> \<not> (\<forall> r. putForward r \<longrightarrow> approved r)"
  using assms by blast

lemma wisdoms_comparison_of_difficult_earthly_knowledge_and_divine_counsel_does_not_make_all_earthly_judgments_unavailable:
  fixes earthly divine :: "'s"
    and plansWithEffort reachedWithoutGift needsDivineDisclosure :: "'s \<Rightarrow> bool"
  assumes "plansWithEffort earthly \<and> reachedWithoutGift earthly"
    "needsDivineDisclosure divine"
    "\<forall> s. needsDivineDisclosure s \<longrightarrow> \<not> reachedWithoutGift s"
  shows "(plansWithEffort earthly \<and> reachedWithoutGift earthly) \<and> (needsDivineDisclosure divine \<and> \<not> reachedWithoutGift divine) \<and> earthly \<noteq> divine \<and> \<not> (\<forall> s. plansWithEffort s \<longrightarrow> \<not> reachedWithoutGift s)"
  using assms by blast

lemma the_psalmists_petition_for_the_way_and_his_desire_to_keep_it_distinguish_external_information_from_inward_obedience:
  fixes remembers obeys :: "'p"
    and knowsWords seeksHelp followsInLove :: "'p \<Rightarrow> bool"
  assumes "knowsWords remembers \<and> knowsWords obeys"
    "seeksHelp obeys \<and> followsInLove obeys"
    "\<not> followsInLove remembers"
  shows "(knowsWords remembers \<and> \<not> followsInLove remembers) \<and> (knowsWords obeys \<and> seeksHelp obeys \<and> followsInLove obeys) \<and> remembers \<noteq> obeys \<and> \<not> (\<forall> p. knowsWords p \<longrightarrow> followsInLove p)"
  using assms by blast

lemma the_inward_command_against_coveting_survives_the_difference_in_promises_motives_and_sacramental_effect_between_the_two_covenants:
  fixes old new :: "'c"
    and coveting :: "'r"
    and giver :: "'d"
    and moral inward :: "'r \<Rightarrow> bool"
    and binding :: "'c \<Rightarrow> 'r \<Rightarrow> bool"
    and promise :: "'c \<Rightarrow> 'g"
    and rite :: "'c \<Rightarrow> 't"
    and confers :: "'t \<Rightarrow> bool"
    and origin :: "'c \<Rightarrow> 'd"
  assumes "moral coveting"
    "\<forall> r. moral r \<longrightarrow> binding old r \<and> binding new r"
    "promise old \<noteq> promise new"
    "\<not> confers (rite old)"
    "confers (rite new)"
    "origin old = giver"
    "origin new = giver"
    "inward coveting"
  shows "(inward coveting \<and> binding old coveting \<and> binding new coveting) \<and> (promise old \<noteq> promise new \<and> rite old \<noteq> rite new) \<and> origin old = origin new \<and> \<not> (\<forall> r. binding old r \<longrightarrow> \<not> inward r)"
proof -
 note h = the_same_moral_command_can_bind_under_both_covenants_without_identity_of_their_promises_or_sacramental_effects[where old=old and new=new and prohibition=coveting and giver=giver and moral=moral and binding=binding and promise=promise and rite=rite and confers=confers and source=origin, OF assms(1-7)]
 from h assms(8) show ?thesis by blast
qed

lemma the_temporal_promise_in_augustines_argument_against_faustus_does_not_fix_the_final_hope_of_every_patriarch_who_received_it:
  fixes patriarch adherent :: "'p"
    and receivesTemporal discernsFigure seeksFuture restsInTemporal :: "'p \<Rightarrow> bool"
  assumes "receivesTemporal patriarch \<and> receivesTemporal adherent"
    "discernsFigure patriarch"
    "\<forall> p. discernsFigure p \<longrightarrow> seeksFuture p"
    "\<forall> p. seeksFuture p \<longrightarrow> \<not> restsInTemporal p"
    "restsInTemporal adherent"
  shows "(receivesTemporal patriarch \<and> seeksFuture patriarch \<and> \<not> restsInTemporal patriarch) \<and> (receivesTemporal adherent \<and> restsInTemporal adherent) \<and> patriarch \<noteq> adherent \<and> \<not> (\<forall> p. receivesTemporal p \<longrightarrow> restsInTemporal p)"
  using assms by blast

lemma the_final_hebrew_refrain_in_psalm_forty_nine_retains_the_failure_to_understand_even_when_the_earlier_refrain_speaks_of_not_abiding:
  fixes hebrew greek :: "'w"
    and earlierCognitive finalCognitive earlierNonAbiding :: "'w \<Rightarrow> bool"
  assumes "earlierNonAbiding hebrew \<and> \<not> earlierCognitive hebrew"
    "finalCognitive hebrew"
    "earlierCognitive greek \<and> finalCognitive greek"
  shows "(earlierNonAbiding hebrew \<and> finalCognitive hebrew \<and> finalCognitive greek) \<and> (earlierCognitive greek \<and> \<not> earlierCognitive hebrew) \<and> \<not> (\<forall> w. finalCognitive w \<longrightarrow> earlierCognitive w)"
  using assms by blast

lemma a_rule_governing_the_loss_of_an_office_can_explain_the_resulting_condition_without_commanding_the_fault_that_brought_about_the_loss:
  fixes person :: "'p"
    and offense loss :: "'a"
    and performed :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and incurs :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and consequence :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and permitted :: "'a \<Rightarrow> bool"
  assumes "performed person offense \<and> \<not> permitted offense"
    "consequence offense loss"
    "\<forall> p a b. performed p a \<longrightarrow> consequence a b \<longrightarrow> incurs p b"
  shows "(performed person offense \<and> \<not> permitted offense \<and> incurs person loss) \<and> \<not> (\<forall> p a b. performed p a \<longrightarrow> consequence a b \<longrightarrow> incurs p b \<longrightarrow> permitted a)"
  using assms by blast

lemma abrahams_descendants_can_be_named_in_a_promise_before_their_birth_without_being_already_present_to_receive_it:
  fixes abraham descendant :: "'p"
    and promise birth :: "'t"
    and announcedTo existsAt namedByPromise :: "'p \<Rightarrow> 't \<Rightarrow> bool"
  assumes "announcedTo abraham promise"
    "\<forall> p t. announcedTo p t \<longrightarrow> existsAt p t"
    "namedByPromise descendant promise \<and> \<not> existsAt descendant promise"
    "existsAt descendant birth"
  shows "(existsAt abraham promise \<and> namedByPromise descendant promise \<and> \<not> announcedTo descendant promise) \<and> promise \<noteq> birth \<and> \<not> (\<forall> p t. namedByPromise p t \<longrightarrow> existsAt p t)"
  using assms by blast

lemma the_tribe_of_judah_exposes_a_change_in_the_priestly_qualification_without_requiring_every_moral_precept_to_change:
  fixes christ :: "'p"
    and office moralRule :: "'r"
    and fromLevi :: "'p \<Rightarrow> bool"
    and canServeBefore servesAfter :: "'p \<Rightarrow> bool"
    and bindsBefore bindsAfter :: "'r \<Rightarrow> bool"
  assumes "\<not> fromLevi christ"
    "\<forall> p. canServeBefore p \<longrightarrow> fromLevi p"
    "servesAfter christ"
    "bindsBefore office"
    "bindsAfter office \<longrightarrow> (\<forall> p. servesAfter p \<longrightarrow> fromLevi p)"
    "bindsBefore moralRule \<and> bindsAfter moralRule"
  shows "(\<not> canServeBefore christ \<and> servesAfter christ) \<and> (bindsBefore office \<and> \<not> bindsAfter office \<and> bindsAfter moralRule) \<and> office \<noteq> moralRule \<and> \<not> (\<forall> r. bindsBefore r \<longrightarrow> \<not> bindsAfter r)"
  using assms by blast

end
