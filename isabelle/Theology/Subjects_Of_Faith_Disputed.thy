theory Subjects_Of_Faith_Disputed
  imports Unity_And_Certainty_Disputed Faith_In_Its_Subjects
begin

lemma identifying_original_contemplation_with_vision_of_the_divine_essence_would_exclude_faith:
  fixes originallyContemplates seesEssence needsFaith :: "'p \<Rightarrow> bool"
    and firstHuman :: "'p"
  assumes "originallyContemplates firstHuman"
    "\<forall> p. originallyContemplates p \<longrightarrow> seesEssence p"
    "\<forall> p. seesEssence p \<longrightarrow> \<not> needsFaith p"
  shows "\<not> needsFaith firstHuman"
  using assms by blast

lemma equating_all_obscurity_with_penal_darkness_would_exclude_faith_in_innocence:
  fixes penalDarkness obscureKnowledge faith :: "'p \<Rightarrow> bool"
    and innocent :: "'p"
  assumes "\<not> penalDarkness innocent"
    "\<forall> p. obscureKnowledge p \<longrightarrow> penalDarkness p"
    "\<forall> p. faith p \<longrightarrow> obscureKnowledge p"
  shows "\<not> faith innocent"
  using assms by blast

lemma taking_pauls_hearing_as_exclusively_exterior_would_require_an_exterior_speaker_in_the_first_state:
  fixes receivesExternalSpeech hasFaith :: "'p \<Rightarrow> bool"
    and firstCreature :: "'p"
  assumes "\<not> receivesExternalSpeech firstCreature"
    "\<forall> p. hasFaith p \<longrightarrow> receivesExternalSpeech p"
  shows "\<not> hasFaith firstCreature"
  using assms by blast

lemma the_first_human_and_angel_share_the_condition_of_approaching_god:
  fixes approachingGod needsFaith :: "'p \<Rightarrow> bool"
    and human angel :: "'p"
  assumes "approachingGod human \<and> approachingGod angel"
    "\<forall> p. approachingGod p \<longrightarrow> needsFaith p"
  shows "needsFaith human \<and> needsFaith angel"
  using assms by blast

lemma superior_prebeatific_contemplation_need_not_be_vision_by_essence:
  fixes elevatedContemplation seesEssence hasBeatificVision :: "'p \<Rightarrow> bool"
    and firstHuman :: "'p"
  assumes "elevatedContemplation firstHuman"
    "\<not> seesEssence firstHuman"
    "\<forall> p. hasBeatificVision p \<longrightarrow> seesEssence p"
  shows "\<exists> p. elevatedContemplation p \<and> \<not> hasBeatificVision p"
  using assms by blast

lemma a_creatures_natural_limit_is_distinct_from_obscurity_due_to_punishment:
  fixes finiteUnderstanding suffersPenalty limitedBeforeDivineLight :: "'p \<Rightarrow> bool"
    and innocent :: "'p"
  assumes "finiteUnderstanding innocent"
    "\<not> suffersPenalty innocent"
    "\<forall> p. finiteUnderstanding p \<longrightarrow> limitedBeforeDivineLight p"
  shows "\<exists> p. limitedBeforeDivineLight p \<and> \<not> suffersPenalty p"
  using assms by blast

lemma inward_divine_instruction_supplies_a_distinct_sense_of_hearing:
  fixes inwardlyInspired receivesTeaching externalPreacher :: "'p \<Rightarrow> bool"
    and firstCreature :: "'p"
  assumes "inwardlyInspired firstCreature"
    "\<forall> p. inwardlyInspired p \<longrightarrow> receivesTeaching p"
    "\<not> externalPreacher firstCreature"
  shows "\<exists> p. receivesTeaching p \<and> \<not> externalPreacher p"
  using assms by blast

lemma making_every_assent_a_good_deliberate_choice_would_exclude_belief_in_the_demons:
  fixes assentsToDivineTruth goodDeliberateWill :: "'p \<Rightarrow> bool"
    and demon :: "'p"
  assumes "\<not> goodDeliberateWill demon"
    "\<forall> p. assentsToDivineTruth p \<longrightarrow> goodDeliberateWill p"
  shows "\<not> assentsToDivineTruth demon"
  using assms by blast

lemma identifying_every_belief_with_a_gratuitous_gift_would_exclude_belief_after_the_loss_of_grace:
  fixes hasBelief retainsGratuitousGift :: "'p \<Rightarrow> bool"
    and demon :: "'p"
  assumes "\<not> retainsGratuitousGift demon"
    "\<forall> p. hasBelief p \<longrightarrow> retainsGratuitousGift p"
  shows "\<not> hasBelief demon"
  using assms by blast

lemma ranking_malice_by_absence_of_belief_alone_would_create_the_comparison_the_objection_rejects:
  fixes believes :: "'p \<Rightarrow> bool"
    and moreMalicious :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and unbeliever demon :: "'p"
  assumes "\<not> believes unbeliever"
    "\<forall> p q. \<not> believes p \<longrightarrow> believes q \<longrightarrow> moreMalicious p q"
    "\<not> moreMalicious unbeliever demon"
  shows "\<not> believes demon"
  using assms by blast

lemma james_assigns_belief_and_trembling_to_the_same_subject:
  fixes demon believes trembles :: "'p \<Rightarrow> bool"
    and subjectOfText :: "'p"
  assumes "demon subjectOfText"
    "believes subjectOfText \<and> trembles subjectOfText"
  shows "\<exists> p. demon p \<and> believes p \<and> trembles p"
  using assms by blast

lemma assent_impelled_by_signs_does_not_itself_merit_praise_for_the_will:
  fixes compelledBySigns assents freelyCommended :: "'p \<Rightarrow> bool"
    and demon :: "'p"
  assumes "compelledBySigns demon"
    "\<forall> p. compelledBySigns p \<longrightarrow> assents p"
    "\<forall> p. freelyCommended p \<longrightarrow> \<not> compelledBySigns p"
  shows "\<exists> p. assents p \<and> \<not> freelyCommended p"
  using assms by blast

lemma a_natural_intellect_recognizing_signs_can_be_distinguished_from_a_gracious_inclination_to_the_good:
  fixes recognizesSigns inclinedToGood gratuitousFaith :: "'p \<Rightarrow> bool"
    and demon :: "'p"
  assumes "recognizesSigns demon"
    "\<not> inclinedToGood demon"
    "\<forall> p. gratuitousFaith p \<longrightarrow> inclinedToGood p"
  shows "\<exists> p. recognizesSigns p \<and> \<not> gratuitousFaith p"
  using assms by blast

lemma forced_recognition_and_a_will_opposed_to_what_is_recognized_can_coexist:
  fixes assents resentsEvidence goodDisposition :: "'p \<Rightarrow> bool"
    and demon :: "'p"
  assumes "assents demon"
    "resentsEvidence demon"
    "\<forall> p. goodDisposition p \<longrightarrow> \<not> resentsEvidence p"
  shows "\<not> (\<forall> p. assents p \<longrightarrow> goodDisposition p)"
  using assms by blast

lemma an_equal_need_for_assistance_would_follow_if_the_two_people_assented_by_the_same_kind_of_act:
  fixes assentsToArticle needsGift :: "'p \<Rightarrow> bool"
    and catholic dissenter :: "'p"
  assumes "assentsToArticle catholic"
    "assentsToArticle dissenter"
    "\<forall> p. assentsToArticle p \<longrightarrow> needsGift p"
  shows "needsGift catholic \<and> needsGift dissenter"
  using assms by blast

lemma one_geometer_can_possess_one_conclusion_without_knowing_another:
  fixes geometrical known :: "'c \<Rightarrow> bool"
    and first second :: "'c"
  assumes "geometrical first \<and> known first"
    "geometrical second \<and> \<not> known second"
  shows "(\<exists> c. geometrical c \<and> known c) \<and> \<not> (\<forall> c. geometrical c \<longrightarrow> known c)"
  using assms by blast

lemma compliance_with_one_precept_does_not_show_compliance_with_all_precepts:
  fixes aPrecept performed :: "'c \<Rightarrow> bool"
    and one another :: "'c"
  assumes "aPrecept one \<and> performed one"
    "aPrecept another \<and> \<not> performed another"
  shows "(\<exists> c. aPrecept c \<and> performed c) \<and> \<not> (\<forall> c. aPrecept c \<longrightarrow> performed c)"
  using assms by blast

lemma one_contrary_rejection_can_violate_a_disposition_that_requires_unrestricted_assent:
  fixes proposed assents :: "'c \<Rightarrow> bool"
    and denied :: "'c"
  assumes "proposed denied"
    "\<not> assents denied"
  shows "\<not> (\<forall> c. proposed c \<longrightarrow> assents c)"
  using assms by blast

lemma sharing_a_proposition_need_not_mean_sharing_the_grounds_for_its_acceptance:
  fixes accepts :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and ground :: "'p \<Rightarrow> 'c \<Rightarrow> 'g"
    and faithful dissenter :: "'p"
    and claim :: "'c"
  assumes "accepts faithful claim \<and> accepts dissenter claim"
    "ground faithful claim \<noteq> ground dissenter claim"
  shows "\<exists> c. accepts faithful c \<and> accepts dissenter c \<and> ground faithful c \<noteq> ground dissenter c"
  using assms by blast

lemma different_proofs_can_make_one_geometrical_conclusion_accessible_without_the_other:
  fixes middle :: "'c \<Rightarrow> 'm"
    and grasped :: "'m \<Rightarrow> bool"
    and provedByKnownMiddle :: "'c \<Rightarrow> bool"
    and one another :: "'c"
  assumes "grasped (middle one)"
    "\<not> grasped (middle another)"
    "\<forall> c. provedByKnownMiddle c \<longleftrightarrow> grasped (middle c)"
  shows "provedByKnownMiddle one \<and> \<not> provedByKnownMiddle another"
  using assms by blast

lemma carrying_out_a_particular_command_with_a_proximate_motive_need_not_establish_perfect_obedience:
  fixes commanded keeps :: "'c \<Rightarrow> bool"
    and perfectObedience :: "bool"
    and first second :: "'c"
  assumes "keeps first"
    "commanded second"
    "\<not> keeps second"
    "perfectObedience \<longrightarrow> (\<forall> c. commanded c \<longrightarrow> keeps c)"
  shows "keeps first \<and> \<not> perfectObedience"
  using assms by blast

lemma a_measure_based_only_on_an_identical_range_of_objects_would_be_equal:
  fixes rangeOfObjects :: "'p \<Rightarrow> 'k"
    and quantity :: "'k \<Rightarrow> 'm"
    and first second :: "'p"
  assumes "rangeOfObjects first = rangeOfObjects second"
  shows "quantity (rangeOfObjects first) = quantity (rangeOfObjects second)"
  using assms by simp

lemma measuring_faith_only_by_which_authority_is_highest_would_leave_no_comparative_difference:
  fixes highestAuthority :: "'p \<Rightarrow> 'r"
    and firstTruth :: "'r"
    and first second :: "'p"
  assumes "highestAuthority first = firstTruth"
    "highestAuthority second = firstTruth"
  shows "highestAuthority first = highestAuthority second"
  using assms by simp

lemma equal_participation_in_a_principle_would_transfer_only_given_an_analogy_about_the_gifts_distribution:
  fixes naturalMeasure giftMeasure :: "'p \<Rightarrow> 'g"
    and first second :: "'p"
  assumes "naturalMeasure first = naturalMeasure second"
    "\<forall> p q. naturalMeasure p = naturalMeasure q \<longrightarrow> giftMeasure p = giftMeasure q"
  shows "giftMeasure first = giftMeasure second"
  using assms by blast

lemma the_matthean_contrast_between_little_and_great_faith_supplies_two_distinguished_cases:
  fixes little great :: "'p \<Rightarrow> bool"
    and peter woman :: "'p"
  assumes "little peter"
    "great woman"
    "\<forall> p. little p \<longrightarrow> \<not> great p"
  shows "peter \<noteq> woman"
  using assms by blast

lemma readiness_to_accept_every_article_is_compatible_with_unequal_explicit_knowledge:
  fixes ready explicit :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and teacher learner :: "'p"
    and detail :: "'c"
  assumes "\<forall> c. ready teacher c \<and> ready learner c"
    "explicit teacher detail"
    "\<not> explicit learner detail"
  shows "(ready teacher detail \<and> ready learner detail) \<and> \<not> (explicit teacher detail \<longleftrightarrow> explicit learner detail)"
  using assms by blast

lemma preferring_one_authority_above_all_others_leaves_open_the_firmness_of_adhesion:
  fixes highest :: "'p \<Rightarrow> 'g"
    and devotion :: "'p \<Rightarrow> 'd"
    and first second :: "'p"
    and firstTruth :: "'g"
  assumes "highest first = firstTruth \<and> highest second = firstTruth"
    "devotion first \<noteq> devotion second"
  shows "highest first = highest second \<and> devotion first \<noteq> devotion second"
  using assms by auto

lemma equal_human_nature_does_not_require_equal_participation_in_a_gratuitous_gift:
  fixes nature :: "'p \<Rightarrow> 'n"
    and measureOfGift :: "'p \<Rightarrow> 'g"
    and first second :: "'p"
  assumes "nature first = nature second"
    "measureOfGift first \<noteq> measureOfGift second"
  shows "\<not> (\<forall> p q. nature p = nature q \<longrightarrow> measureOfGift p = measureOfGift q)"
  using assms by blast

end
