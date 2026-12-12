theory The_Goodness_Of_The_Mosaic_Law_And_The_Office_Of_Its_Messengers
  imports Aquinas_PropheticSightAndKnowledgeFromEffects Moral_Old_Law Changing_Conditions_Custom_And_Entrusted_Dispensation
begin

lemma a_non_good_precept_in_ezekiel_would_disprove_the_goodness_of_the_whole_law_if_every_kind_of_goodness_were_required_in_every_precept:
  fixes oldLaw :: "'l"
    and rite :: "'r"
    and partOf :: "'r \<Rightarrow> 'l \<Rightarrow> bool"
    and goodPrecept :: "'r \<Rightarrow> bool"
    and goodLaw :: "'l \<Rightarrow> bool"
  assumes "partOf rite oldLaw"
    "\<not> goodPrecept rite"
    "\<forall> l. goodLaw l \<longrightarrow> (\<forall> r. partOf r l \<longrightarrow> goodPrecept r)"
  shows "\<not> goodLaw oldLaw"
  using assms by blast

lemma a_rite_that_discloses_the_worshippers_need_of_cleansing_can_fail_to_confer_the_grace_that_cleanses:
  fixes offering :: "'r"
    and witnessesFault confersGrace cleanses :: "'r \<Rightarrow> bool"
  assumes "witnessesFault offering"
    "\<not> confersGrace offering"
    "\<forall> r. cleanses r \<longrightarrow> confersGrace r"
  shows "(witnessesFault offering \<and> \<not> cleanses offering) \<and> \<not> (\<forall> r. witnessesFault r \<longrightarrow> cleanses r)"
  using assms by blast

lemma the_growth_of_transgression_after_the_command_in_romans_contradicts_a_good_law_only_on_a_causal_reading:
  fixes law :: "'l"
    and occasionForFault causesHarm benefits good :: "'l \<Rightarrow> bool"
  assumes "occasionForFault law"
    "\<forall> l. occasionForFault l \<longrightarrow> causesHarm l"
    "\<forall> l. causesHarm l \<longrightarrow> \<not> benefits l"
    "\<forall> l. good l \<longrightarrow> benefits l"
  shows "\<not> good law"
  using assms by blast

lemma sin_taking_occasion_from_a_prohibition_can_explain_increased_guilt_without_assigning_the_efficient_cause_of_sin_to_the_command:
  fixes sin command :: "'x"
    and takesOccasion :: "'x \<Rightarrow> 'x \<Rightarrow> bool"
    and prohibits efficientlyCauses aggravatesBreach :: "'x \<Rightarrow> bool"
  assumes "takesOccasion sin command"
    "prohibits command"
    "\<forall> x. prohibits x \<longrightarrow> aggravatesBreach x"
    "efficientlyCauses sin \<and> \<not> efficientlyCauses command"
  shows "(takesOccasion sin command \<and> aggravatesBreach command \<and> \<not> efficientlyCauses command) \<and> sin \<noteq> command"
  using assms by metis

lemma peters_unbearable_yoke_would_refute_the_laws_goodness_if_the_required_possibility_meant_fulfilment_without_assistance:
  fixes yoke :: "'l"
    and good possibleUnaided :: "'l \<Rightarrow> bool"
  assumes "\<not> possibleUnaided yoke"
    "\<forall> l. good l \<longrightarrow> possibleUnaided l"
  shows "\<not> good yoke"
  using assms by blast

lemma the_runner_in_the_psalm_can_keep_the_precepts_with_aid_which_the_written_rule_does_not_itself_impart:
  fixes runner :: "'p"
    and instructed aided canKeep receivesFromText :: "'p \<Rightarrow> bool"
  assumes "instructed runner"
    "aided runner"
    "\<forall> p. instructed p \<longrightarrow> aided p \<longrightarrow> canKeep p"
    "\<not> receivesFromText runner"
  shows "(aided runner \<and> canKeep runner \<and> \<not> receivesFromText runner) \<and> \<not> (\<forall> p. canKeep p \<longrightarrow> receivesFromText p)"
  using assms by blast

lemma pauls_praise_of_the_command_in_romans_is_compatible_with_the_limit_on_what_the_old_law_can_confer:
  fixes law :: "'l"
    and holy consonant good confersGrace perfect :: "'l \<Rightarrow> bool"
  assumes "holy law"
    "consonant law"
    "\<forall> l. consonant l \<longrightarrow> good l"
    "\<not> confersGrace law"
    "\<forall> l. perfect l \<longrightarrow> confersGrace l"
  shows "(holy law \<and> good law \<and> \<not> perfect law) \<and> \<not> (\<forall> l. good l \<longrightarrow> perfect l)"
proof -
  note degrees = the_old_law_can_be_good_and_incomplete[where oldLaw=law and consonant=consonant and good=good and confersGrace=confersGrace and perfect=perfect, OF assms(2-5)]
  from degrees assms(1) show ?thesis by blast
qed

lemma a_failure_of_absolute_perfection_excludes_a_divine_work_only_under_an_absolute_reading_of_deuteronomy:
  fixes law :: "'l"
    and divine finished :: "'l \<Rightarrow> bool"
  assumes "\<not> finished law"
    "\<forall> l. divine l \<longrightarrow> finished l"
  shows "\<not> divine law"
  using assms by blast

lemma perfection_in_a_pedagogical_stage_need_not_include_the_perfection_of_the_end_of_education:
  fixes childhood :: "'s"
    and fitsStage readyForEnd perfectAtStage perfectAbsolutely :: "'s \<Rightarrow> bool"
  assumes "fitsStage childhood"
    "\<not> readyForEnd childhood"
    "\<forall> s. fitsStage s \<longrightarrow> perfectAtStage s"
    "\<forall> s. perfectAbsolutely s \<longrightarrow> readyForEnd s"
  shows "(perfectAtStage childhood \<and> \<not> perfectAbsolutely childhood) \<and> \<not> (\<forall> s. perfectAtStage s \<longrightarrow> perfectAbsolutely s)"
  using assms by blast

lemma the_end_of_the_earlier_command_in_hebrews_would_exclude_divine_origin_if_every_divine_institution_had_to_endure_perpetually:
  fixes earlier :: "'r"
    and fromGod enduring :: "'r \<Rightarrow> bool"
  assumes "\<not> enduring earlier"
    "\<forall> r. fromGod r \<longrightarrow> enduring r"
  shows "\<not> fromGod earlier"
  using assms by blast

lemma ceasing_to_be_under_a_tutor_after_reaching_the_intended_stage_is_compatible_with_the_tutors_previous_usefulness:
  fixes preparation arrival :: "'t"
    and underTutor suitedToTime :: "'t \<Rightarrow> bool"
  assumes "underTutor preparation"
    "\<forall> t. underTutor t \<longrightarrow> suitedToTime t"
    "\<not> underTutor arrival"
  shows "(suitedToTime preparation \<and> \<not> underTutor arrival) \<and> \<not> (\<forall> t. underTutor t)"
  using assms by blast

lemma the_command_as_an_occasion_of_sin_would_exclude_a_wise_lawgiver_if_every_such_occasion_had_to_be_removed:
  fixes command :: "'l"
    and occasion permittedByWise :: "'l \<Rightarrow> bool"
  assumes "occasion command"
    "\<forall> l. permittedByWise l \<longrightarrow> \<not> occasion l"
  shows "\<not> permittedByWise command"
  using assms by blast

lemma discovering_ones_inability_to_meet_a_known_command_can_turn_self_confidence_toward_a_request_for_grace:
  fixes learner :: "'p"
    and presumes discoversFailure humbled seeksAid :: "'p \<Rightarrow> bool"
  assumes "presumes learner"
    "\<forall> p. presumes p \<longrightarrow> discoversFailure p \<longrightarrow> humbled p"
    "\<forall> p. humbled p \<longrightarrow> seeksAid p"
  shows "(discoversFailure learner \<longrightarrow> seeksAid learner) \<and> (\<not> seeksAid learner \<longrightarrow> \<not> discoversFailure learner)"
  using assms by blast

lemma the_universal_will_to_save_excludes_an_insufficient_law_only_if_it_has_to_be_the_whole_saving_provision:
  fixes law :: "'l"
    and givenByGod sufficientAlone :: "'l \<Rightarrow> bool"
    and willsSalvation :: "bool"
  assumes "willsSalvation"
    "\<not> sufficientAlone law"
    "\<forall> l. willsSalvation \<longrightarrow> givenByGod l \<longrightarrow> sufficientAlone l"
  shows "\<not> givenByGod law"
  using assms by blast

lemma faith_in_the_mediator_supplies_the_fathers_with_a_saving_aid_alongside_an_insufficient_law:
  fixes father disciple :: "'p"
    and trustsMediator receivesAid justified byTextAlone :: "'p \<Rightarrow> bool"
  assumes "trustsMediator father \<and> trustsMediator disciple"
    "\<forall> p. trustsMediator p \<longrightarrow> receivesAid p"
    "\<forall> p. trustsMediator p \<longrightarrow> justified p"
    "\<not> byTextAlone father"
  shows "(receivesAid father \<and> justified father \<and> justified disciple) \<and> \<not> (\<forall> p. justified p \<longrightarrow> byTextAlone p)"
  using assms by blast

lemma christs_identification_of_honoring_ones_parents_as_gods_command_supplies_an_instance_of_divine_legislation_in_the_mosaic_text:
  fixes honor :: "'p"
    and mosaic calledDivine fromGod :: "'p \<Rightarrow> bool"
  assumes "mosaic honor"
    "calledDivine honor"
    "\<forall> p. calledDivine p \<longrightarrow> fromGod p"
  shows "(\<exists> p. mosaic p \<and> fromGod p) \<and> \<not> (\<forall> p. mosaic p \<longrightarrow> \<not> fromGod p)"
  using assms by blast

lemma the_divine_first_person_in_exodus_excludes_an_angelic_messenger_only_if_the_grammatical_speaker_is_the_sole_agent_of_delivery:
  fixes god angel :: "'p"
    and speaksAsLord delivers :: "'p \<Rightarrow> bool"
  assumes "speaksAsLord god"
    "god \<noteq> angel"
    "\<forall> p. speaksAsLord p \<longrightarrow> (\<forall> a. delivers a \<longrightarrow> a = p)"
  shows "\<not> delivers angel"
  using assms by metis

lemma gregorys_two_designations_of_the_messenger_can_follow_from_outward_ministry_and_the_divine_source_of_the_utterance:
  fixes angel god :: "'a"
    and serves speaksFor :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and calledAngel calledLord :: "'a \<Rightarrow> bool"
  assumes "serves angel god"
    "speaksFor angel god"
    "\<forall> a. serves a god \<longrightarrow> calledAngel a"
    "\<forall> a. speaksFor a god \<longrightarrow> calledLord a"
    "angel \<noteq> god"
  shows "(calledAngel angel \<and> calledLord angel \<and> angel \<noteq> god) \<and> \<not> (\<forall> a. calledLord a \<longrightarrow> a = god)"
  using assms by blast

lemma taking_face_to_face_in_exodus_as_immediate_instruction_puts_moses_in_direct_receipt_of_the_law_on_the_objectors_reading:
  fixes moses :: "'p"
    and receives delivers faceToFace instructedImmediately :: "'p \<Rightarrow> bool"
  assumes "delivers moses"
    "\<forall> p. delivers p \<longrightarrow> receives p"
    "faceToFace moses"
    "\<forall> p. receives p \<longrightarrow> faceToFace p \<longrightarrow> instructedImmediately p"
  shows "instructedImmediately moses"
  using assms by blast

lemma the_encounter_described_as_face_to_face_can_precede_a_request_for_vision_still_desired_by_moses:
  fixes encounter :: "'t"
    and ordinary seesSign seesNature faceToFace desiresNature :: "'t \<Rightarrow> bool"
  assumes "ordinary encounter \<and> seesSign encounter"
    "\<forall> t. ordinary t \<longrightarrow> \<not> seesNature t"
    "faceToFace encounter"
    "desiresNature encounter"
  shows "(\<exists> t. seesSign t \<and> \<not> seesNature t) \<and> (faceToFace encounter \<and> desiresNature encounter \<and> \<not> seesNature encounter) \<and> \<not> (\<forall> t. faceToFace t \<longrightarrow> seesNature t)"
proof -
  note witness = the_gloss_on_exodus_distinguishes_mortal_apparitions_from_vision_of_the_nature[where prophet=encounter and ordinary=ordinary and seesImage=seesSign and seesNature=seesNature, OF assms(1,2)]
  from witness assms show ?thesis by blast
qed

lemma reserving_the_institution_of_saving_law_to_its_prince_excludes_angelic_promulgation_only_if_every_messenger_must_be_its_prince:
  fixes angel :: "'p"
    and minister sovereign promulgates :: "'p \<Rightarrow> bool"
  assumes "minister angel"
    "\<forall> p. minister p \<longrightarrow> \<not> sovereign p"
    "\<forall> p. promulgates p \<longrightarrow> sovereign p"
  shows "\<not> promulgates angel"
  using assms by blast

lemma the_ministers_promulgation_leaves_the_laws_institution_with_its_principal_author:
  fixes god angel :: "'a"
    and law :: "'l"
    and serves :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and delivers authors :: "'a \<Rightarrow> 'l \<Rightarrow> bool"
  assumes "serves angel god"
    "delivers angel law"
    "\<forall> a p x. serves a p \<longrightarrow> delivers a x \<longrightarrow> authors p x"
    "angel \<noteq> god"
  shows "(delivers angel law \<and> authors god law) \<and> \<not> (\<forall> a p. delivers a law \<longrightarrow> authors p law \<longrightarrow> a = p)"
proof -
  note h = a_minister_can_deliver_what_derives_from_a_principal_giver[where god=god and angel=angel and l=law and serves=serves and delivers=delivers and authors=authors, OF assms(1-3)]
  from h assms(4) show ?thesis by blast
qed

lemma galatians_names_the_mediator_and_stephen_names_the_receiving_community_in_testimony_to_angelic_delivery:
  fixes law :: "'l"
    and throughAngels inMediatorsHand receivedByPeople :: "'l \<Rightarrow> bool"
  assumes "throughAngels law \<and> inMediatorsHand law"
    "receivedByPeople law"
  shows "\<exists> l. throughAngels l \<and> inMediatorsHand l \<and> receivedByPeople l"
  using assms by blast

end
