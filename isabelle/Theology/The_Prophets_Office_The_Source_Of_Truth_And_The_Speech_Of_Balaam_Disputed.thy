theory The_Prophets_Office_The_Source_Of_Truth_And_The_Speech_Of_Balaam_Disputed
  imports Moral_Need_For_Grace Lombard_Signs_And_Permission_Arguments What_Experience_Can_Forecast_And_How_Prophecy_Is_Received_Disputed
begin

lemma wisdoms_description_of_holy_prophets_does_not_make_holiness_necessary_for_every_prophetic_gift:
  fixes prophesies charity sanctified :: "'p \<Rightarrow> bool"
    and speaker :: "'p"
  assumes "prophesies speaker"
    "\<not> charity speaker"
    "\<forall> p. sanctified p \<longrightarrow> charity p"
  shows "\<not> (\<forall> p. prophesies p \<longrightarrow> sanctified p)"
  by (rule a_prophetic_charism_can_serve_the_community_without_sanctifying_its_recipient[where hasProphecy=prophesies and charity=charity and sanctifyingGrace=sanctified and speaker=speaker, OF assms])

lemma disclosing_a_message_for_others_and_sharing_knowledge_as_with_a_friend_do_not_have_identical_conditions:
  fixes carriesMessage charitablyKnows personallyFriends :: "'p \<Rightarrow> bool"
    and herald :: "'p"
  assumes "carriesMessage herald"
    "\<not> charitablyKnows herald"
    "\<forall> p. personallyFriends p \<longrightarrow> charitablyKnows p"
  shows "\<not> (\<forall> p. carriesMessage p \<longrightarrow> personallyFriends p)"
  using assms by blast

lemma the_wolf_image_in_matthew_cannot_describe_every_unjust_speaker_without_a_premise_about_harmful_intention:
  fixes unjust harmfulAim wolf :: "'p \<Rightarrow> bool"
    and teacher :: "'p"
  assumes "unjust teacher \<and> \<not> harmfulAim teacher"
    "\<forall> p. wolf p \<longrightarrow> harmfulAim p"
  shows "\<not> (\<forall> p. unjust p \<longrightarrow> wolf p)"
  using assms by blast

lemma the_person_best_for_a_particular_gift_need_not_be_the_person_of_highest_character_overall:
  fixes suited morallyBest :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "suited recipient"
    "\<not> morallyBest recipient"
  shows "\<not> (\<forall> p. suited p \<longrightarrow> morallyBest p)"
  using assms by blast

lemma a_speaker_with_the_prophetic_gift_can_lack_charity_and_therefore_the_sanctifying_grace_which_entails_it:
  fixes saul saint :: "'p"
    and prophesies unjust charity sanctified :: "'p \<Rightarrow> bool"
  assumes "prophesies saul"
    "unjust saul"
    "\<forall> p. unjust p \<longrightarrow> \<not> charity p"
    "charity saint"
    "\<not> prophesies saint"
    "\<forall> p. sanctified p \<longrightarrow> charity p"
  shows "(prophesies saul \<and> \<not> sanctified saul) \<and> \<not> (\<forall> p. charity p \<longrightarrow> prophesies p)"
proof -
 have cases: "(prophesies saul \<and> \<not> charity saul) \<and> (charity saint \<and> \<not> prophesies saint) \<and> \<not>(\<forall>p. prophesies p \<longrightarrow> charity p) \<and> \<not>(\<forall>p. charity p \<longrightarrow> prophesies p)"
  by (rule neither_prophetic_power_nor_the_absence_of_an_outward_sign_settles_whether_charity_is_present[where saul=saul and saint=saint and prophesies=prophesies and unjust=unjust and charitablyLives=charity, OF assms(1-5)])
 from cases assms(6) show ?thesis by blast
qed

lemma the_benefit_intended_for_the_listeners_can_be_present_without_the_speakers_personal_sanctification:
  fixes gift charity sanctified :: "'p \<Rightarrow> bool"
    and speaker :: "'p"
  assumes "gift speaker"
    "\<not> charity speaker"
    "\<forall> p. sanctified p \<longrightarrow> charity p"
  shows "\<not> (\<forall> p. gift p \<longrightarrow> sanctified p)"
  by (rule wisdoms_description_of_holy_prophets_does_not_make_holiness_necessary_for_every_prophetic_gift[where prophesies=gift and charity=charity and sanctified=sanctified and speaker=speaker, OF assms])

lemma gregorys_loving_knowledge_of_the_friends_in_john_is_one_mode_in_which_divine_secrets_are_known:
  fixes announces lovesAsKnown friend :: "'p \<Rightarrow> bool"
    and herald :: "'p"
  assumes "announces herald"
    "\<not> lovesAsKnown herald"
    "\<forall> p. friend p \<longrightarrow> lovesAsKnown p"
  shows "\<not> (\<forall> p. announces p \<longrightarrow> friend p)"
  by (rule disclosing_a_message_for_others_and_sharing_knowledge_as_with_a_friend_do_not_have_identical_conditions[where carriesMessage=announces and charitablyKnows=lovesAsKnown and personallyFriends=friend and herald=herald, OF assms])

lemma a_person_who_has_a_fault_can_still_lack_the_aim_of_destroying_others_required_by_the_image_of_the_wolf:
  fixes unjust harmfulAim wolf :: "'p \<Rightarrow> bool"
    and teacher :: "'p"
  assumes "unjust teacher \<and> \<not> harmfulAim teacher"
    "\<forall> p. wolf p \<longrightarrow> harmfulAim p"
  shows "\<not> (\<forall> p. unjust p \<longrightarrow> wolf p)"
  by (rule the_wolf_image_in_matthew_cannot_describe_every_unjust_speaker_without_a_premise_about_harmful_intention[where unjust=unjust and harmfulAim=harmfulAim and wolf=wolf and teacher=teacher, OF assms])

lemma fitness_for_this_distribution_and_unqualified_personal_excellence_make_different_claims:
  fixes suited bestOverall :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "suited recipient"
    "\<not> bestOverall recipient"
  shows "\<not> (\<forall> p. suited p \<longrightarrow> bestOverall p)"
  by (rule the_person_best_for_a_particular_gift_need_not_be_the_person_of_highest_character_overall[where suited=suited and morallyBest=bestOverall and recipient=recipient, OF assms])

lemma cassiodoruss_definition_of_prophecy_in_its_primary_sense_does_not_exhaust_every_scriptural_use_of_the_title:
  fixes hidden communicatedByCreature divinelyAuthorized :: "'p \<Rightarrow> bool"
    and report :: "'p"
  assumes "hidden report"
    "communicatedByCreature report"
    "\<not> divinelyAuthorized report"
  shows "\<exists> p. hidden p \<and> communicatedByCreature p \<and> \<not> divinelyAuthorized p"
  by (rule relative_superiority_of_knowledge_does_not_establish_divine_revelation[where hiddenFromHumans=hidden and communicatedByCreatedSpirit=communicatedByCreature and directlyAuthorized=divinelyAuthorized and report=report, OF assms])

lemma the_absence_of_intellectual_illumination_does_not_exclude_communication_by_a_sensible_word_or_image:
  fixes receivesImage enlightened communicated :: "'c \<Rightarrow> bool"
    and content :: "'c"
  assumes "receivesImage content"
    "\<not> enlightened content"
    "\<forall> c. receivesImage c \<longrightarrow> communicated c"
  shows "\<exists> c. communicated c \<and> \<not> enlightened c"
  using assms by blast

lemma a_sign_shared_by_opposed_sources_cannot_by_itself_discriminate_between_them:
  fixes sign :: "'p \<Rightarrow> 's"
    and authorized :: "'p \<Rightarrow> bool"
    and good bad :: "'p"
  assumes "sign good = sign bad"
    "authorized good \<and> \<not> authorized bad"
  shows "\<not> (\<forall> a b. sign a = sign b \<longrightarrow> (authorized a \<longleftrightarrow> authorized b))"
  using assms by blast

datatype kings_count = Corpus_Latin_Count | Dominican_Count | Nova_Vulgata_Count
fun persons_called_prophets :: "kings_count \<Rightarrow> nat \<times> nat" where
 "persons_called_prophets Corpus_Latin_Count = (350,400)"
| "persons_called_prophets Dominican_Count = (450,400)"
| "persons_called_prophets Nova_Vulgata_Count = (450,400)"

lemma both_counts_in_first_kings_give_a_nonempty_group_named_prophets_of_baal:
 "(\<forall>w. 0 < fst (persons_called_prophets w) \<and> snd (persons_called_prophets w) = 400) \<and> fst (persons_called_prophets Corpus_Latin_Count) \<noteq> fst (persons_called_prophets Nova_Vulgata_Count)"
proof
 show "\<forall>w. 0 < fst (persons_called_prophets w) \<and> snd (persons_called_prophets w) = 400"
   by (rule allI, rename_tac w, case_tac w, simp_all)
 show "fst (persons_called_prophets Corpus_Latin_Count) \<noteq> fst (persons_called_prophets Nova_Vulgata_Count)" by simp
qed

lemma prophecy_properly_so_called_has_a_divine_source_while_a_qualified_title_can_mark_an_inferior_claim:
  fixes hidden createdReport authorized :: "'p \<Rightarrow> bool"
    and report :: "'p"
  assumes "hidden report"
    "createdReport report"
    "\<not> authorized report"
  shows "\<exists> p. hidden p \<and> createdReport p \<and> \<not> authorized p"
  by (rule cassiodoruss_definition_of_prophecy_in_its_primary_sense_does_not_exhaust_every_scriptural_use_of_the_title[where hidden=hidden and communicatedByCreature=createdReport and divinelyAuthorized=authorized and report=report, OF assms])

lemma a_received_representation_can_communicate_a_report_while_leaving_divine_illumination_absent:
  fixes image enlightened communicated :: "'c \<Rightarrow> bool"
    and content :: "'c"
  assumes "image content"
    "\<not> enlightened content"
    "\<forall> c. image c \<longrightarrow> communicated c"
  shows "\<exists> c. communicated c \<and> \<not> enlightened c"
  by (rule the_absence_of_intellectual_illumination_does_not_exclude_communication_by_a_sensible_word_or_image[where receivesImage=image and enlightened=enlightened and communicated=communicated and content=content, OF assms])

lemma a_false_unconditional_prediction_fails_the_test_of_divine_speech_without_making_every_successful_prediction_divine:
  fixes prophetic taught trueOf :: "'p \<Rightarrow> bool"
    and ground :: "'p \<Rightarrow> 'g"
    and firstTruth :: "'g"
    and falseWord :: "'p"
  assumes "\<forall> p. prophetic p \<longrightarrow> taught p"
    "\<forall> p. taught p \<longrightarrow> ground p = firstTruth"
    "\<forall> p. ground p = firstTruth \<longrightarrow> trueOf p"
    "\<not> trueOf falseWord"
  shows "\<not> prophetic falseWord"
proof -
 have exclusion: "\<forall>p. \<not> trueOf p \<longrightarrow> \<not> prophetic p"
  by (rule a_false_enunciation_cannot_derive_from_the_first_truth_as_prophetic_teaching[where prophetic=prophetic and taught=taught and trueOf=trueOf and ground=ground and firstTruth=firstTruth, OF assms(1-3)])
 from exclusion assms(4) show ?thesis by blast
qed

lemma the_spirits_relation_to_the_truth_of_an_assertion_is_distinct_from_divine_approval_of_the_deed_it_reports_or_special_inspiration_of_its_speaker:
  fixes theft :: "'a"
    and report :: "'s"
    and reports :: "'s \<Rightarrow> 'a \<Rightarrow> bool"
    and forbiddenAct :: "'a \<Rightarrow> bool"
    and trueOf forbiddenAssertion divineMotion specialLight :: "'s \<Rightarrow> bool"
  assumes "reports report theft"
    "forbiddenAct theft"
    "trueOf report"
    "\<forall> s. trueOf s \<longrightarrow> \<not> forbiddenAssertion s"
    "\<forall> s. trueOf s \<longrightarrow> divineMotion s"
    "\<not> specialLight report"
  shows "\<not> (\<forall> a s. forbiddenAct a \<longrightarrow> reports s a \<longrightarrow> forbiddenAssertion s) \<and> (trueOf report \<and> forbiddenAct theft) \<and> divineMotion report \<and> \<not> specialLight report"
proof -
 have distinction: "\<not>(\<forall>a s. forbiddenAct a \<longrightarrow> reports s a \<longrightarrow> forbiddenAssertion s) \<and> (trueOf report \<and> forbiddenAct theft)"
  by (rule the_prohibition_of_theft_cannot_be_transferred_to_the_truthful_assertion_that_it_occurs[where theft=theft and report=report and reports=reports and forbiddenAct=forbiddenAct and trueAssertion=trueOf and forbiddenAssertion=forbiddenAssertion, OF assms(1-4)])
 have motion: "divineMotion report \<and> \<not> specialLight report"
  by (rule divine_motion_and_further_illumination_have_different_scopes[where understands=trueOf and divineMotion=divineMotion and addedLight=specialLight and ordinary=report, OF assms(3,5,6)])
 from distinction motion show ?thesis by blast
qed

lemma the_exclusion_of_falsehood_from_the_spirit_of_truth_does_not_make_every_sentence_of_a_deceptive_teacher_false:
  fixes teaches trueOf :: "'p \<Rightarrow> bool"
    and accurate falsehood :: "'p"
  assumes "teaches accurate"
    "trueOf accurate"
    "teaches falsehood"
    "\<not> trueOf falsehood"
  shows "(\<exists> p. teaches p \<and> trueOf p) \<and> \<not> (\<forall> p. teaches p \<longrightarrow> trueOf p)"
  by (rule truth_in_one_statement_does_not_establish_the_truth_of_a_whole_teaching[where teaches=teaches and trueOf=trueOf and accurate=accurate and falsehood=falsehood, OF assms])

lemma what_a_created_speaker_has_from_its_nature_and_the_fault_it_has_from_itself_have_distinct_origins:
  fixes nature fault :: "'a"
    and fromGod positive lacksGood :: "'a \<Rightarrow> bool"
  assumes "fromGod nature"
    "\<forall> a. fromGod a \<longrightarrow> positive a"
    "lacksGood fault"
    "\<forall> a. lacksGood a \<longrightarrow> \<not> positive a"
  shows "nature \<noteq> fault \<and> \<not> fromGod fault"
  by (rule a_defection_due_to_lack_is_not_a_positive_nature_produced_by_the_creator[where creature=nature and fault=fault and madeByGod=fromGod and positive=positive and lacksDueGood=lacksGood, OF assms])

lemma the_oracle_of_the_star_can_be_true_on_the_lips_of_the_same_balaam_whom_the_gloss_calls_a_diviner:
  fixes speaks :: "'p \<Rightarrow> 'u \<Rightarrow> bool"
    and classedAsDiviner :: "'p \<Rightarrow> bool"
    and trueOf :: "'u \<Rightarrow> bool"
    and balaam :: "'p"
    and utteredWord :: "'u"
  assumes "classedAsDiviner balaam"
    "speaks balaam utteredWord \<and> trueOf utteredWord"
  shows "\<not> (\<forall> p u. classedAsDiviner p \<longrightarrow> speaks p u \<longrightarrow> \<not> trueOf u)"
  using assms by blast

lemma the_speaker_identified_as_a_diviner_can_receive_a_different_source_for_the_particular_oracle:
  fixes speaks :: "'p \<Rightarrow> 'u \<Rightarrow> bool"
    and ordinaryOffice :: "'p \<Rightarrow> bool"
    and divinelyGiven trueOf :: "'u \<Rightarrow> bool"
    and balaam :: "'p"
    and utteredWord :: "'u"
  assumes "ordinaryOffice balaam"
    "speaks balaam utteredWord"
    "divinelyGiven utteredWord"
    "\<forall> u. divinelyGiven u \<longrightarrow> trueOf u"
  shows "divinelyGiven utteredWord \<and> \<not> (\<forall> p u. ordinaryOffice p \<longrightarrow> speaks p u \<longrightarrow> \<not> trueOf u)"
proof
 show "divinelyGiven utteredWord" by (rule assms(3))
 have event: "speaks balaam utteredWord \<and> trueOf utteredWord" using assms(2-4) by blast
 show "\<not>(\<forall>p u. ordinaryOffice p \<longrightarrow> speaks p u \<longrightarrow> \<not> trueOf u)"
  by (rule the_oracle_of_the_star_can_be_true_on_the_lips_of_the_same_balaam_whom_the_gloss_calls_a_diviner[where speaks=speaks and classedAsDiviner=ordinaryOffice and trueOf=trueOf and balaam=balaam and utteredWord=utteredWord, OF assms(1) event])
qed

lemma one_source_being_always_true_is_consistent_with_another_speakers_teaching_containing_both_true_and_false_statements:
  fixes teaches trueOf :: "'p \<Rightarrow> bool"
    and accurate falsehood :: "'p"
  assumes "teaches accurate"
    "trueOf accurate"
    "teaches falsehood"
    "\<not> trueOf falsehood"
  shows "(\<exists> p. teaches p \<and> trueOf p) \<and> \<not> (\<forall> p. teaches p \<longrightarrow> trueOf p)"
  by (rule the_exclusion_of_falsehood_from_the_spirit_of_truth_does_not_make_every_sentence_of_a_deceptive_teacher_false[where teaches=teaches and trueOf=trueOf and accurate=accurate and falsehood=falsehood, OF assms])

lemma a_created_capacity_to_know_truth_can_be_from_god_while_a_defect_in_its_use_is_not_a_positive_nature_made_by_god:
  fixes capacity fault :: "'a"
    and fromGod positive lacksGood :: "'a \<Rightarrow> bool"
  assumes "fromGod capacity"
    "\<forall> a. fromGod a \<longrightarrow> positive a"
    "lacksGood fault"
    "\<forall> a. lacksGood a \<longrightarrow> \<not> positive a"
  shows "capacity \<noteq> fault \<and> \<not> fromGod fault"
  by (rule what_a_created_speaker_has_from_its_nature_and_the_fault_it_has_from_itself_have_distinct_origins[where nature=capacity and fault=fault and fromGod=fromGod and positive=positive and lacksGood=lacksGood, OF assms])

end
