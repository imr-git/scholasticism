theory One_End_And_The_Fulfillment_Of_Precept_And_Promise
  imports Moral_Law_Fulfillment The_Time_Of_The_Gift_And_The_Scope_Of_The_Apostolic_Promise
begin

lemma identity_of_the_faith_of_the_ancients_and_the_moderns_entails_identical_law_only_if_faith_determines_the_entire_legal_order:
  fixes ancients later :: "'p"
    and faithOf :: "'p \<Rightarrow> 'f"
    and lawOf :: "'p \<Rightarrow> 'l"
  assumes "faithOf ancients = faithOf later"
    "\<forall> p q. faithOf p = faithOf q \<longrightarrow> lawOf p = lawOf q"
  shows "lawOf ancients = lawOf later"
  using assms by blast

lemma a_common_object_of_faith_can_be_anticipated_in_one_profession_and_confessed_as_accomplished_in_another:
  fixes fathers disciples :: "'p"
    and event :: "'e"
    and confessed :: "'p \<Rightarrow> 'e"
    and awaits :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "confessed fathers = event \<and> confessed disciples = event"
    "awaits fathers event \<and> \<not> awaits disciples event"
  shows "confessed fathers = confessed disciples \<and> fathers \<noteq> disciples"
  using assms by metis

lemma the_double_counterexample_from_leviticus_hebrews_and_mark_defeats_an_exclusive_assignment_of_love_and_temporal_promises:
  fixes earlier later :: "'p"
    and underOld underNew seeksHeaven receivesTemporal :: "'p \<Rightarrow> bool"
  assumes "underOld earlier \<and> seeksHeaven earlier"
    "underNew later \<and> receivesTemporal later"
  shows "\<not> (\<forall> p. underOld p \<longrightarrow> \<not> seeksHeaven p) \<and> \<not> (\<forall> p. underNew p \<longrightarrow> \<not> receivesTemporal p)"
  using assms by blast

lemma the_hand_may_be_restrained_for_fear_even_while_the_will_retains_its_object_whereas_love_changes_the_ground_of_abstention:
  fixes fearful loving :: "'p"
    and abstains lovesJustice stillWillsFault :: "'p \<Rightarrow> bool"
  assumes "abstains fearful \<and> stillWillsFault fearful"
    "lovesJustice loving"
    "\<forall> p. lovesJustice p \<longrightarrow> abstains p"
    "\<forall> p. lovesJustice p \<longrightarrow> \<not> stillWillsFault p"
  shows "(abstains fearful \<and> abstains loving) \<and> (stillWillsFault fearful \<and> \<not> stillWillsFault loving) \<and> \<not> (\<forall> p. abstains p \<longrightarrow> \<not> stillWillsFault p)"
  using assms by blast

lemma hebrews_praises_faith_before_the_gospel_and_luke_commands_an_action_under_the_gospel:
  fixes elder :: "'p"
    and memorial :: "'a"
    and ancient believed :: "'p \<Rightarrow> bool"
    and evangelical enjoined :: "'a \<Rightarrow> bool"
  assumes "ancient elder \<and> believed elder"
    "evangelical memorial \<and> enjoined memorial"
  shows "\<not> (\<forall> p. ancient p \<longrightarrow> \<not> believed p) \<and> \<not> (\<forall> a. evangelical a \<longrightarrow> \<not> enjoined a)"
  using assms by blast

lemma mosess_choice_in_hebrews_places_him_among_those_justified_through_christ_before_the_gospels_external_institution:
  fixes moses :: "'p"
    and valuesReproach believesInChrist receivesGrace participates :: "'p \<Rightarrow> bool"
  assumes "valuesReproach moses"
    "\<forall> p. valuesReproach p \<longrightarrow> believesInChrist p"
    "\<forall> p. believesInChrist p \<longrightarrow> receivesGrace p"
    "\<forall> p. receivesGrace p \<longrightarrow> participates p"
  shows "believesInChrist moses \<and> participates moses"
  using assms by blast

lemma the_change_of_priesthood_in_hebrews_seven_requires_a_corresponding_change_of_law:
  fixes former later :: "'l"
    and priesthood :: "'l \<Rightarrow> 'p"
  assumes "priesthood former \<noteq> priesthood later"
  shows "former \<noteq> later"
  using assms by metis

lemma common_subjection_to_god_and_unequal_nearness_to_adult_action_allow_one_final_end_with_distinct_disciplines:
  fixes oldLaw newLaw :: "'l"
    and godward :: "'g"
    and endOf :: "'l \<Rightarrow> 'g"
    and training :: "'l \<Rightarrow> 'm"
    and readyForAdultAct :: "'m \<Rightarrow> bool"
  assumes "endOf oldLaw = godward \<and> endOf newLaw = godward"
    "\<not> readyForAdultAct (training oldLaw)"
    "readyForAdultAct (training newLaw)"
  shows "endOf oldLaw = endOf newLaw \<and> oldLaw \<noteq> newLaw"
proof (rule one_end_is_compatible_with_different_modes_of_formation[where mode=training])
  from assms(1) show "endOf oldLaw = endOf newLaw" by simp
  from assms(2,3) show "training oldLaw \<noteq> training newLaw" by metis
qed

lemma the_galatians_objection_requires_the_continuing_observance_of_every_rite_to_follow_from_its_fulfillment:
  fixes circumcision :: "'r"
    and fulfills continues :: "'r \<Rightarrow> bool"
  assumes "\<not> continues circumcision"
    "\<forall> r. fulfills r \<longrightarrow> continues r"
  shows "\<not> fulfills circumcision"
  using assms by blast

lemma once_the_promised_gift_is_delivered_the_fulfilled_sign_can_cease_to_be_appropriate_as_a_profession_that_the_gift_is_still_future:
  fixes figure :: "'r"
    and professesFuture appropriate giftDelivered :: "'r \<Rightarrow> bool"
  assumes "professesFuture figure"
    "\<forall> r. appropriate r \<longrightarrow> \<not> professesFuture r"
    "giftDelivered figure"
  shows "(giftDelivered figure \<and> \<not> appropriate figure) \<and> \<not> (\<forall> r. giftDelivered r \<longrightarrow> appropriate r)"
proof -
  note n = a_sign_of_future_fulfillment_ceases_to_fit_once_fulfilled[where professesStillFuture=professesFuture and appropriateAfterFulfillment=appropriate and rite=figure, OF assms(1,2)]
  from n assms(3) show ?thesis by blast
qed

lemma opposed_commands_about_the_same_case_would_defeat_a_claim_that_the_later_rule_fulfills_every_earlier_requirement:
  fixes separation :: "'a"
    and earlierRequires laterForbids :: "'a \<Rightarrow> bool"
    and fulfills :: "bool"
  assumes "earlierRequires separation \<and> laterForbids separation"
    "fulfills \<longrightarrow> (\<forall> a. earlierRequires a \<longrightarrow> \<not> laterForbids a)"
  shows "\<not> fulfills"
  using assms by blast

lemma a_required_writing_can_delay_a_contemplated_repudiation_and_leave_room_for_reconciliation_without_requiring_the_separation:
  fixes disputed :: "'c"
    and contemplates needsWriting opportunity reconciles completes :: "'c \<Rightarrow> bool"
  assumes "contemplates disputed"
    "\<forall> c. contemplates c \<longrightarrow> needsWriting c"
    "\<forall> c. needsWriting c \<longrightarrow> opportunity c"
    "reconciles disputed"
    "\<forall> c. reconciles c \<longrightarrow> \<not> completes c"
  shows "(needsWriting disputed \<and> opportunity disputed \<and> \<not> completes disputed) \<and> \<not> (\<forall> c. contemplates c \<longrightarrow> completes c)"
  using assms by blast

lemma an_apparent_sabbath_breach_excludes_fulfillment_only_if_the_observers_classification_is_sound:
  fixes healing :: "'a"
    and judgedBreach actualBreach consistentWithLaw :: "'a \<Rightarrow> bool"
  assumes "judgedBreach healing"
    "\<forall> a. judgedBreach a \<longrightarrow> actualBreach a"
    "\<forall> a. actualBreach a \<longrightarrow> \<not> consistentWithLaw a"
  shows "\<not> consistentWithLaw healing"
  using assms by blast

lemma allowing_care_for_an_animal_on_the_sabbath_under_an_order_of_goods_supports_the_case_of_healing_a_person:
  fixes animalCare healing :: "'a"
    and allowed forbidsAllCare :: "'a \<Rightarrow> bool"
    and atLeastAsUrgent :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
  assumes "allowed animalCare"
    "atLeastAsUrgent healing animalCare"
    "\<forall> a b. atLeastAsUrgent a b \<longrightarrow> allowed b \<longrightarrow> allowed a"
    "\<forall> a. forbidsAllCare a \<longrightarrow> \<not> allowed a"
  shows "allowed healing \<and> \<not> forbidsAllCare healing"
  using assms by blast

lemma the_absence_of_an_explicit_restatement_of_a_judicial_precept_would_exclude_fulfillment_only_under_an_exhaustive_restatement_criterion:
  fixes judicial :: "'c"
    and inLaw restated :: "'c \<Rightarrow> bool"
    and fulfillsAll :: "bool"
  assumes "inLaw judicial"
    "\<not> restated judicial"
    "fulfillsAll \<longrightarrow> (\<forall> c. inLaw c \<longrightarrow> restated c)"
  shows "\<not> fulfillsAll"
  using assms by blast

lemma the_judicial_example_of_requital_can_preserve_public_concern_for_justice_while_excluding_private_vindictiveness:
  fixes claimant :: "'p"
    and seeksRight readyToBear pursuesFromSpite :: "'p \<Rightarrow> bool"
  assumes "seeksRight claimant"
    "readyToBear claimant"
    "\<forall> p. readyToBear p \<longrightarrow> \<not> pursuesFromSpite p"
  shows "(seeksRight claimant \<and> \<not> pursuesFromSpite claimant) \<and> \<not> (\<forall> p. seeksRight p \<longrightarrow> pursuesFromSpite p)"
  using assms by blast

lemma the_jot_and_stroke_test_in_matthew_five_restricts_any_claim_of_passing_away_before_accomplishment:
  fixes mark :: "'s"
    and passed accomplished :: "'s \<Rightarrow> bool"
    and missionToFulfill :: "bool"
  assumes "missionToFulfill"
    "\<forall> s. passed s \<longrightarrow> accomplished s"
    "\<not> accomplished mark"
  shows "missionToFulfill \<and> \<not> passed mark"
  using assms by blast

lemma the_gift_promised_and_figured_the_protection_against_perjury_and_the_optional_counsel_supply_distinct_modes_of_fulfillment:
  fixes practitioner :: "'a"
    and justice :: "'g"
    and promises figures given :: "'g \<Rightarrow> bool"
    and avoids riskRemoved guarded :: "'a \<Rightarrow> bool"
    and counseled required :: "'a \<Rightarrow> bool"
  assumes "promises justice \<and> figures justice"
    "given justice"
    "avoids practitioner"
    "\<forall> a. avoids a \<longrightarrow> riskRemoved a"
    "\<forall> a. riskRemoved a \<longrightarrow> guarded a"
    "counseled practitioner \<and> \<not> required practitioner"
  shows "(promises justice \<and> figures justice \<and> given justice) \<and> guarded practitioner \<and> \<not> (\<forall> a. counseled a \<longrightarrow> required a)"
proof -
  note guarded = a_protective_counsel_can_fulfill_an_earlier_precept[where avoidsNeedlessOath=avoids and avoidsOccasion=riskRemoved and safeguardsPrecept=guarded and a=practitioner, OF assms(3-5)]
  from guarded assms(1,2,6) show ?thesis by blast
qed

end
