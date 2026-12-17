theory Chosen_Witnesses_And_The_Order_Of_Their_Evidence
  imports Speech_And_Instruction Bodily_Reality_Glory_And_The_Witness_Of_The_Scars
begin

lemma public_merit_requires_a_public_manifestation_only_under_a_corresponding_rule_about_the_reward:
  fixes passion :: "'e"
    and publicMerit rewardPublic :: "'e \<Rightarrow> bool"
  assumes "publicMerit passion"
    "\<forall> e. publicMerit e \<longrightarrow> rewardPublic e"
  shows "rewardPublic passion"
  using assms by blast

lemma rules_for_public_rewards_in_this_life_do_not_settle_who_sees_a_reward_in_glory:
  fixes passion resurrection :: "'e"
    and publiclyVisible orderedToSalvation :: "'e \<Rightarrow> bool"
  assumes "publiclyVisible passion"
    "orderedToSalvation resurrection"
    "\<not> publiclyVisible resurrection"
  shows "passion \<noteq> resurrection \<and> \<not> (\<forall> e. orderedToSalvation e \<longrightarrow> publiclyVisible e)"
  using assms by metis

lemma a_good_for_all_would_require_universal_firsthand_manifestation_under_an_immediacy_rule:
  fixes benefits seesDirectly :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. benefits p"
    "\<forall> p. benefits p \<longrightarrow> seesDirectly p"
  shows "\<forall> p. seesDirectly p"
  using assms by blast

lemma a_general_reception_of_the_resurrection_message_can_extend_beyond_its_immediate_witnesses:
  fixes witness hearer :: "'p"
    and saw believes :: "'p \<Rightarrow> bool"
  assumes "saw witness"
    "believes hearer"
    "\<not> saw hearer"
  shows "(\<exists> p. saw p) \<and> (\<exists> p. believes p \<and> \<not> saw p)"
  by (rule knowledge_from_chosen_witnesses_can_extend_beyond_their_own_number[where witness=witness and laterBeliever=hearer and sawRisen=saw and believesThroughTestimony=believes, OF assms(1-3)])

lemma the_objection_concerning_women_requires_every_witness_to_hold_the_same_public_office:
  fixes mary :: "'p"
    and publicOffice canWitness :: "'p \<Rightarrow> bool"
  assumes "\<not> publicOffice mary"
    "\<forall> p. canWitness p \<longrightarrow> publicOffice p"
  shows "\<not> canWitness mary"
  using assms by blast

lemma the_womens_mandate_to_tell_the_disciples_does_not_require_the_office_invoked_in_the_objection:
  fixes mary :: "'p"
    and privateGift authorized assembly reports :: "'p \<Rightarrow> bool"
  assumes "privateGift mary"
    "\<not> authorized mary"
    "\<forall> p. assembly p \<longrightarrow> authorized p"
    "reports mary"
  shows "(\<exists> p. privateGift p \<and> \<not> assembly p) \<and> reports mary"
proof -
  have teaching: "\<exists> p. privateGift p \<and> \<not> assembly p" by (rule a_restriction_on_public_office_does_not_entail_incapacity_for_private_instruction[where privateTeachingGift=privateGift and authorizedPublicly=authorized and mayTeachAssembly=assembly and womanTeacher=mary, OF assms(1-3)])
  with assms(4) show ?thesis by blast
qed

lemma acts_ten_restricts_the_immediate_appearance_to_appointed_witnesses:
  fixes one other :: "'p"
    and appointed saw :: "'p \<Rightarrow> bool"
  assumes "saw one"
    "\<forall> p. saw p \<longrightarrow> appointed p"
    "\<not> appointed other"
  shows "(\<exists> p. saw p \<and> appointed p) \<and> \<not> saw other"
  using assms by blast

lemma the_value_of_eyewitness_evidence_does_not_specify_whether_the_transition_or_its_result_must_be_seen:
  fixes apostle :: "'p"
    and witnesses sawTransition :: "'p \<Rightarrow> bool"
  assumes "witnesses apostle"
    "\<forall> p. witnesses p \<longrightarrow> sawTransition p"
  shows "sawTransition apostle"
  using assms by blast

lemma observing_the_living_subject_previously_known_dead_gives_eyewitness_evidence_for_a_transition_one_did_not_see:
  fixes disciple :: "'p"
    and knewDeath sawAlive sawTransition hasEvidence :: "'p \<Rightarrow> bool"
  assumes "knewDeath disciple"
    "sawAlive disciple"
    "\<forall> p. knewDeath p \<longrightarrow> sawAlive p \<longrightarrow> hasEvidence p"
    "\<not> sawTransition disciple"
  shows "hasEvidence disciple \<and> \<not> (\<forall> p. hasEvidence p \<longrightarrow> sawTransition p)"
  using assms by blast

lemma seeing_the_ascension_would_require_seeing_the_resurrection_only_on_equal_terms_of_visibility:
  fixes ascension rising :: "'e"
    and seen :: "'e \<Rightarrow> bool"
    and alike :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "seen ascension"
    "alike ascension rising"
    "\<forall> a b. alike a b \<longrightarrow> seen a \<longrightarrow> seen b"
  shows "seen rising"
  using assms by blast

lemma seeing_the_departure_from_earth_does_not_mean_seeing_the_arrival_in_heaven:
  fixes ascension :: "'e"
    and sawStart sawEnd :: "'e \<Rightarrow> bool"
  assumes "sawStart ascension"
    "\<not> sawEnd ascension"
  shows "sawStart ascension \<and> \<not> (\<forall> e. sawStart e \<longrightarrow> sawEnd e)"
  using assms by blast

lemma a_visible_figure_would_require_visible_fulfillment_if_every_feature_transferred:
  fixes lazarus christ :: "'e"
    and visible :: "'e \<Rightarrow> bool"
    and figures :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "figures lazarus christ"
    "visible lazarus"
    "\<forall> a b. figures a b \<longrightarrow> visible a \<longrightarrow> visible b"
  shows "visible christ"
  using assms by blast

lemma lazaruss_return_to_familiar_mortal_life_does_not_furnish_the_same_exemplar_of_visibility:
  fixes lazarus christ :: "'p"
    and returns diesAgain definitive :: "'p \<Rightarrow> bool"
  assumes "returns lazarus"
    "diesAgain lazarus"
    "\<forall> p. definitive p \<longrightarrow> \<not> diesAgain p"
    "definitive christ"
  shows "(returns lazarus \<and> \<not> definitive lazarus) \<and> definitive christ"
  by (rule an_earlier_return_to_mortal_life_does_not_defeat_priority_in_immortal_resurrection[where earlier=lazarus and christ=christ and returnsToLife=returns and diesAgain=diesAgain and perfectRising=definitive, OF assms(1-4)])

lemma the_first_appearance_to_mary_is_distinct_from_her_having_observed_the_resurrection_itself:
  fixes mary :: "'p"
    and firstAppearance sawTransition :: "'p \<Rightarrow> bool"
  assumes "firstAppearance mary"
    "\<not> sawTransition mary"
  shows "firstAppearance mary \<and> \<not> (\<forall> p. firstAppearance p \<longrightarrow> sawTransition p)"
  using assms by blast

lemma continuous_companionship_follows_if_maximal_amount_of_presence_always_best_serves_both_ends:
  fixes continual :: "'m"
    and mostConsoling mostConfirming fitting :: "'m \<Rightarrow> bool"
  assumes "mostConsoling continual"
    "mostConfirming continual"
    "\<forall> m. mostConsoling m \<longrightarrow> mostConfirming m \<longrightarrow> fitting m"
  shows "fitting continual"
  using assms by blast

lemma frequent_manifestation_can_give_confirmation_without_continual_companionship:
  fixes repeated :: "'m"
    and confirms continual :: "'m \<Rightarrow> bool"
  assumes "confirms repeated"
    "\<not> continual repeated"
  shows "\<not> (\<forall> m. confirms m \<longrightarrow> continual m)"
  using assms by blast

lemma the_location_of_the_assembled_disciples_would_be_required_if_it_were_the_only_fitting_location:
  fixes actual gathering :: "'l"
    and fitting :: "'l \<Rightarrow> bool"
  assumes "fitting actual"
    "\<forall> l. fitting l \<longrightarrow> l = gathering"
  shows "actual = gathering"
  using assms by blast

lemma the_absence_of_a_report_leaves_the_intervening_location_underdetermined:
  fixes a b :: "'l"
    and consistent :: "'l \<Rightarrow> bool"
  assumes "consistent a"
    "consistent b"
    "a \<noteq> b"
  shows "\<not> (\<forall> x y. consistent x \<longrightarrow> consistent y \<longrightarrow> x = y)"
  using assms by blast

lemma the_first_days_frequency_would_extend_to_every_day_only_under_a_uniformity_rule:
  fixes first later :: "'t"
    and count :: "'t \<Rightarrow> nat"
  assumes "count first = 5"
    "count later = count first"
  shows "count later = 5"
  using assms by metis

lemma an_incomplete_list_of_appearances_does_not_give_the_number_of_all_appearances:
  fixes event :: "'e"
    and occurred listed :: "'e \<Rightarrow> bool"
  assumes "occurred event"
    "\<not> listed event"
  shows "\<not> (\<forall> e. occurred e \<longrightarrow> listed e)"
  using assms by blast

lemma an_earlier_jerusalem_appearance_would_breach_the_galilee_promise_if_it_were_a_promise_of_first_location:
  fixes first jerusalem galilee :: "'l"
  assumes "first = jerusalem"
    "jerusalem \<noteq> galilee"
  shows "first \<noteq> galilee"
  using assms by metis

lemma a_promised_meeting_in_galilee_can_follow_an_earlier_meeting_in_jerusalem:
  fixes early later :: "'t"
    and jerusalem galilee :: "'l"
    and location :: "'t \<Rightarrow> 'l"
  assumes "location early = jerusalem"
    "location later = galilee"
    "jerusalem \<noteq> galilee"
  shows "(\<exists> t. location t = galilee) \<and> early \<noteq> later"
  using assms by metis

lemma an_interval_without_companionship_would_exclude_continuous_companionship:
  fixes interval :: "'t"
    and accompanies :: "'t \<Rightarrow> bool"
  assumes "\<not> accompanies interval"
  shows "\<not> (\<forall> t. accompanies t)"
  using assms by blast

end
