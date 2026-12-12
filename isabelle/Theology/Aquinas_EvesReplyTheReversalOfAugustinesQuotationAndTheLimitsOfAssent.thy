theory Aquinas_EvesReplyTheReversalOfAugustinesQuotationAndTheLimitsOfAssent
  imports Aquinas_TheFirstTeacherTheNamingOfAnimalsAndTheStonesInTheRiver Lombard_Growth_And_Temptation_Arguments
begin

lemma the_order_of_seduction_and_the_outward_transgression_does_not_place_seduction_before_every_interior_fault:
  fixes pride seduction deed :: "nat"
  assumes "pride < seduction \<and> seduction < deed"
  shows "(pride < deed \<and> seduction < deed) \<and> \<not> seduction < pride"
  using assms by auto

lemma the_masters_account_of_what_eve_thought_and_his_account_of_the_speaker_do_not_identify_the_causes:
  fixes createdPower tempter :: "'cause"
    and supposed actual :: "'cause \<Rightarrow> bool"
  assumes "supposed createdPower"
    "actual tempter"
    "createdPower \<noteq> tempter"
    "\<forall> a b. actual a \<longrightarrow> actual b \<longrightarrow> a = b"
  shows "(supposed createdPower \<and> \<not> actual createdPower) \<and> \<not> (\<forall> c. supposed c \<longrightarrow> actual c)"
  using the_womans_belief_in_a_created_power_of_speech_does_not_identify_the_serpents_actual_speaker[where createdVoice=createdPower and tempter=tempter and considered=supposed and actual=actual, OF assms] assms(1) by blast

lemma the_change_of_apparent_size_with_distance_does_not_force_a_change_of_judgment_about_the_objects_size:
  fixes nearView farView judgedSize :: "nat"
  assumes "farView < nearView"
  shows "nearView \<noteq> farView \<and> \<not> (nearView = judgedSize \<and> farView = judgedSize)"
  using assms by auto

lemma augustines_recognition_that_he_was_dreaming_can_coexist_with_his_mistake_about_the_friend_to_whom_he_seemed_to_speak:
  fixes bodilyScene imaginedFriend :: "'content"
    and appears recognizesImage mistakes :: "'content \<Rightarrow> bool"
  assumes "appears bodilyScene \<and> recognizesImage bodilyScene \<and> \<not> mistakes bodilyScene"
    "appears imaginedFriend \<and> mistakes imaginedFriend"
  shows "(\<exists> x. appears x \<and> recognizesImage x \<and> \<not> mistakes x) \<and> (\<exists> x. appears x \<and> mistakes x) \<and> bodilyScene \<noteq> imaginedFriend"
  using assms by blast

lemma a_false_report_about_a_future_event_can_be_heard_without_the_hearer_knowing_either_the_event_or_the_truth_of_the_report:
  fixes prediction :: "'report"
    and hears independentlyKnows trueReport accepts :: "'report \<Rightarrow> bool"
  assumes "hears prediction \<and> \<not> independentlyKnows prediction \<and> \<not> trueReport prediction"
    "\<not> accepts prediction"
  shows "(hears prediction \<and> \<not> trueReport prediction) \<and> \<not> (\<forall> r. hears r \<longrightarrow> \<not> independentlyKnows r \<longrightarrow> accepts r)"
  using assms by blast

lemma taking_the_true_for_false_and_taking_the_false_for_true_are_independent_directions_of_error_on_the_same_test_cases:
  fixes truth falsehood :: "'claim"
    and trueOf affirmedByYesJudge affirmedByNoJudge :: "'claim \<Rightarrow> bool"
  assumes "trueOf truth \<and> \<not> trueOf falsehood"
    "\<forall> p. affirmedByYesJudge p"
    "\<forall> p. \<not> affirmedByNoJudge p"
  shows "((\<forall> p. trueOf p \<longrightarrow> affirmedByYesJudge p) \<and> \<not> (\<forall> p. affirmedByYesJudge p \<longrightarrow> trueOf p)) \<and> ((\<forall> p. affirmedByNoJudge p \<longrightarrow> trueOf p) \<and> \<not> (\<forall> p. trueOf p \<longrightarrow> affirmedByNoJudge p))"
  using assms by blast

lemma the_exclusion_of_every_intellectual_evil_in_the_state_of_rectitude_excludes_even_a_slight_adherence_to_falsehood:
  fixes innocence :: "'state"
    and hasIntellectualEvil assentsToFalse incompleteKnowledge lacksGlory :: "'state \<Rightarrow> bool"
  assumes "\<not> hasIntellectualEvil innocence"
    "\<forall> s. assentsToFalse s \<longrightarrow> hasIntellectualEvil s"
    "incompleteKnowledge innocence \<and> lacksGlory innocence"
  shows "(incompleteKnowledge innocence \<and> lacksGlory innocence \<and> \<not> assentsToFalse innocence) \<and> \<not> (\<forall> s. incompleteKnowledge s \<longrightarrow> assentsToFalse s)"
  using assms by blast

lemma error_from_the_lower_powers_is_excluded_while_original_order_persists_without_making_every_object_present_to_the_intellect:
  fixes innocence :: "'state"
    and rectitude lowerInterference mistaken knowsAll :: "'state \<Rightarrow> bool"
  assumes "rectitude innocence"
    "\<forall> x. mistaken x \<longrightarrow> lowerInterference x"
    "\<forall> x. rectitude x \<longrightarrow> \<not> lowerInterference x"
    "\<not> knowsAll innocence"
  shows "(\<not> mistaken innocence \<and> \<not> knowsAll innocence) \<and> \<not> (\<forall> s. \<not> mistaken s \<longrightarrow> knowsAll s)"
  using original_rectitude_excludes_error_from_a_disordered_lower_power[where adam=innocence and deceived=mistaken and lowerInterference=lowerInterference and rectitude=rectitude, OF assms(1,2,3)] assms(4) by blast

lemma augustines_prior_love_of_ones_own_power_places_the_seduction_after_an_interior_fault_and_before_the_outward_act:
  fixes pride deception deed :: "nat"
    and recallsCommand :: "nat \<Rightarrow> bool"
  assumes "pride < deception"
    "deception < deed"
    "recallsCommand deception"
  shows "(recallsCommand deception \<and> pride < deed) \<and> \<not> (deception < pride) \<and> \<not> (deed \<le> deception)"
  using assms by auto

lemma an_extraordinary_operation_through_the_serpent_would_not_give_speech_to_the_serpent_by_nature:
  fixes serpent :: "'subject"
    and speechOccurred naturalSpeaker usedByAnother :: "'subject \<Rightarrow> bool"
  assumes "speechOccurred serpent"
    "usedByAnother serpent \<and> \<not> naturalSpeaker serpent"
  shows "(speechOccurred serpent \<and> usedByAnother serpent) \<and> \<not> (\<forall> s. speechOccurred s \<longrightarrow> naturalSpeaker s)"
  using assms by blast

lemma a_rational_judgment_corrected_for_distance_can_match_the_object_although_the_visual_presentation_differs:
  fixes appearance judged actualSize :: "nat"
  assumes "appearance < actualSize"
    "judged = actualSize"
  shows "judged \<noteq> appearance \<and> \<not> (judged \<noteq> actualSize)"
  using assms by auto

lemma a_dream_appearance_during_suspended_rational_use_need_not_be_an_imputable_waking_judgment:
  fixes dream :: "'episode"
    and hasImages usesReason imputed :: "'episode \<Rightarrow> bool"
  assumes "hasImages dream \<and> \<not> usesReason dream"
    "\<forall> x. imputed x \<longrightarrow> usesReason x"
  shows "(hasImages dream \<and> \<not> imputed dream) \<and> \<not> (\<forall> x. hasImages x \<longrightarrow> imputed x)"
  using assms by blast

lemma a_true_judgment_of_possibility_can_accompany_a_false_prediction_without_any_assent_to_its_actual_fulfillment:
  fixes reported :: "'event"
    and possible actual acceptsPossible acceptsActual :: "'event \<Rightarrow> bool"
  assumes "possible reported \<and> \<not> actual reported"
    "acceptsPossible reported \<and> \<not> acceptsActual reported"
  shows "(acceptsPossible reported \<and> possible reported) \<and> (\<not> acceptsActual reported \<and> \<not> actual reported) \<and> \<not> (\<forall> e. acceptsPossible e \<longrightarrow> actual e)"
  using assms by blast

lemma the_case_of_an_already_proud_will_that_did_not_seek_help_does_not_refute_the_alternative_of_divine_protection_during_integrity:
  fixes innocent temptation :: "'stage"
    and intact sought receivesAid :: "'stage \<Rightarrow> bool"
  assumes "intact innocent \<and> sought innocent"
    "\<not> intact temptation \<and> \<not> sought temptation \<and> \<not> receivesAid temptation"
    "\<forall> t. intact t \<longrightarrow> sought t \<longrightarrow> receivesAid t"
  shows "(receivesAid innocent \<and> \<not> receivesAid temptation) \<and> innocent \<noteq> temptation \<and> \<not> (\<forall> t. receivesAid t)"
  using assms by blast

end
