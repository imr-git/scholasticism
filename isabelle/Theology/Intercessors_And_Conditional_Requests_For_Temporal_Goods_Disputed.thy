theory Intercessors_And_Conditional_Requests_For_Temporal_Goods_Disputed
  imports Petition_Practical_Reason_And_An_Unchanged_Disposition_Disputed
begin

lemma the_objection_from_divine_worship_requires_every_addressee_of_a_prayer_to_be_its_object_of_worship:
  fixes invoked worshipped :: "'p \<Rightarrow> bool"
    and god :: "'p"
  assumes "\<forall> p. invoked p \<longrightarrow> worshipped p"
    "\<forall> p. worshipped p \<longrightarrow> p = god"
  shows "\<forall> p. invoked p \<longrightarrow> p = god"
  using assms by blast

lemma the_argument_about_a_hidden_petition_needs_all_knowledge_of_it_to_be_natural_knowledge:
  fixes naturallyKnows knowsPetition :: "'p \<Rightarrow> bool"
    and departed :: "'p"
  assumes "\<not> naturallyKnows departed"
    "\<forall> p. knowsPetition p \<longrightarrow> naturallyKnows p"
  shows "\<not> knowsPetition departed"
  using assms by blast

lemma union_by_grace_alone_does_not_pick_out_the_saints_addressed_in_prayer:
  fixes unitedByGrace invokedInPrayer :: "'p \<Rightarrow> bool"
    and pilgrim :: "'p"
  assumes "unitedByGrace pilgrim"
    "\<not> invokedInPrayer pilgrim"
  shows "\<not> (\<forall> p. unitedByGrace p \<longrightarrow> invokedInPrayer p)"
  using assms by blast

lemma job_is_cited_for_an_appeal_to_one_of_the_holy_ones:
  fixes holyOne mayAppealTo :: "'p \<Rightarrow> bool"
    and addressee :: "'p"
  assumes "holyOne addressee"
    "\<forall> p. holyOne p \<longrightarrow> mayAppealTo p"
  shows "\<exists> p. holyOne p \<and> mayAppealTo p"
  using assms by blast

lemma a_saint_asked_to_intercede_need_not_be_treated_as_the_source_of_the_requested_grace:
  fixes intercedes grantsGrace :: "'p \<Rightarrow> bool"
    and saint god :: "'p"
  assumes "intercedes saint"
    "saint \<noteq> god"
    "\<forall> p. grantsGrace p \<longrightarrow> p = god"
  shows "\<exists> p. intercedes p \<and> \<not> grantsGrace p"
  using assms by (rule an_intercessor_can_be_invoked_without_being_the_giver_of_grace)

lemma a_petition_unknown_by_natural_power_can_be_made_known_to_the_blessed_in_the_word:
  fixes naturallyKnows shownInWord knowsRequest :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and saint :: "'p"
    and inwardRequest :: "'r"
  assumes "\<not> naturallyKnows saint inwardRequest"
    "shownInWord saint inwardRequest"
    "\<forall> p r. shownInWord p r \<longrightarrow> knowsRequest p r"
  shows "knowsRequest saint inwardRequest \<and> \<not> naturallyKnows saint inwardRequest"
  using assms by blast

lemma conversation_can_make_a_request_known_to_a_living_person_without_vision_of_the_word:
  fixes hearsSpeech knowsByConversation seesInWord :: "'p \<Rightarrow> 'r \<Rightarrow> bool"
    and friend :: "'p"
    and request :: "'r"
  assumes "hearsSpeech friend request"
    "\<forall> p r. hearsSpeech p r \<longrightarrow> knowsByConversation p r"
    "\<not> seesInWord friend request"
  shows "knowsByConversation friend request \<and> \<not> seesInWord friend request"
  using assms by blast

lemma uncertainty_about_the_fitting_object_rules_out_a_determinate_petition_only_under_a_knowledge_requirement:
  fixes fittingKnownUnaided mayAskDefinitely :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "\<not> fittingKnownUnaided good"
    "\<forall> g. mayAskDefinitely g \<longrightarrow> fittingKnownUnaided g"
  shows "\<not> mayAskDefinitely good"
  using assms by blast

lemma asking_definitely_conflicts_with_conformity_only_if_every_such_request_attempts_to_change_the_divine_will:
  fixes determinate asksToChangeDivineWill fitting :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. determinate a \<longrightarrow> asksToChangeDivineWill a"
    "\<forall> a. asksToChangeDivineWill a \<longrightarrow> \<not> fitting a"
  shows "\<forall> a. determinate a \<longrightarrow> \<not> fitting a"
  using assms by blast

lemma the_objection_from_invitation_exhausts_the_goods_to_ask_for_only_if_invitation_makes_asking_pointless:
  fixes good evil invited mayAsk :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. evil g \<or> good g"
    "\<forall> g. evil g \<longrightarrow> \<not> mayAsk g"
    "\<forall> g. good g \<longrightarrow> invited g"
    "\<forall> g. invited g \<longrightarrow> \<not> mayAsk g"
  shows "\<forall> g. \<not> mayAsk g"
  using assms by blast

lemma the_prescribed_petitions_in_matthew_and_luke_supply_determinate_things_the_disciple_can_ask:
  fixes determinate taughtToAsk mayAsk :: "'g \<Rightarrow> bool"
    and bread :: "'g"
  assumes "determinate bread"
    "taughtToAsk bread"
    "\<forall> g. taughtToAsk g \<longrightarrow> mayAsk g"
  shows "\<not> (\<forall> g. determinate g \<longrightarrow> \<not> mayAsk g)"
  using assms by blast

lemma the_spirits_assistance_in_romans_can_supply_right_desire_where_unaided_judgment_is_insufficient:
  fixes unaidedKnowledge inspiredHolyDesire asksRightly :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "\<not> unaidedKnowledge person"
    "inspiredHolyDesire person"
    "\<forall> p. inspiredHolyDesire p \<longrightarrow> asksRightly p"
  shows "asksRightly person \<and> \<not> unaidedKnowledge person"
  using assms by blast

lemma asking_for_salvation_can_conform_the_petitioners_aim_to_the_revealed_divine_will:
  fixes desiredByPetitioner willedByGod :: "'g \<Rightarrow> bool"
    and salvation :: "'g"
  assumes "desiredByPetitioner salvation"
    "willedByGod salvation"
  shows "\<exists> g. desiredByPetitioner g \<and> willedByGod g"
  using assms by blast

lemma prayer_can_be_a_way_of_approaching_the_good_to_which_a_person_is_already_invited:
  fixes invitedTo approachedByPrayer fittingRequest :: "'g \<Rightarrow> bool"
    and good :: "'g"
  assumes "invitedTo good"
    "approachedByPrayer good"
    "\<forall> g. invitedTo g \<longrightarrow> approachedByPrayer g \<longrightarrow> fittingRequest g"
  shows "invitedTo good \<and> fittingRequest good"
  using assms by blast

lemma seeking_the_kingdom_first_forbids_petition_for_sustenance_only_if_first_means_exclusively:
  fixes mayAsk maySeekPrincipally :: "'g \<Rightarrow> bool"
    and sustenance :: "'g"
  assumes "\<not> maySeekPrincipally sustenance"
    "\<forall> g. mayAsk g \<longrightarrow> maySeekPrincipally g"
  shows "\<not> mayAsk sustenance"
  using assms by blast

lemma the_injunction_against_anxiety_forbids_asking_for_food_only_if_every_such_request_is_anxious:
  fixes requestsFood forbiddenAnxiety fitting :: "'a \<Rightarrow> bool"
    and prayer :: "'a"
  assumes "requestsFood prayer"
    "\<forall> a. requestsFood a \<longrightarrow> forbiddenAnxiety a"
    "\<forall> a. forbiddenAnxiety a \<longrightarrow> \<not> fitting a"
  shows "\<not> fitting prayer"
  using assms by blast

lemma the_visible_good_objection_needs_attention_to_temporal_things_to_detain_the_mind_in_them:
  fixes concernsTemporal restsInTemporal turnedToGod :: "'a \<Rightarrow> bool"
    and petition :: "'a"
  assumes "concernsTemporal petition"
    "\<forall> a. concernsTemporal a \<longrightarrow> restsInTemporal a"
    "\<forall> a. restsInTemporal a \<longrightarrow> \<not> turnedToGod a"
  shows "\<not> turnedToGod petition"
  using assms by blast

lemma one_harmful_use_of_a_temporal_good_rules_out_unconditional_utility_in_every_circumstance:
  fixes usefulIn :: "'c \<Rightarrow> bool"
    and harmfulCircumstance :: "'c"
  assumes "\<not> usefulIn harmfulCircumstance"
  shows "\<not> (\<forall> c. usefulIn c)"
  using assms by blast

lemma the_request_in_proverbs_is_specified_as_the_necessities_of_life:
  fixes temporal scripturallyRequested :: "'g \<Rightarrow> bool"
    and necessaryFood :: "'g"
  assumes "temporal necessaryFood"
    "scripturallyRequested necessaryFood"
  shows "\<exists> g. temporal g \<and> scripturallyRequested g"
  using assms by blast

lemma priority_in_dignity_does_not_require_every_petition_for_the_kingdom_to_precede_all_requests_for_food_in_time:
  fixes timeOfSeeking priorityRank :: "'g \<Rightarrow> nat"
    and kingdom sustenance :: "'g"
  assumes "timeOfSeeking kingdom = timeOfSeeking sustenance"
    "priorityRank kingdom < priorityRank sustenance"
  shows "priorityRank kingdom < priorityRank sustenance \<and> \<not> (timeOfSeeking kingdom < timeOfSeeking sustenance)"
  using assms by auto

lemma due_concern_about_bread_does_not_entail_the_disordered_solicitude_prohibited_in_matthew:
  fixes caresForTemporal displacesSpiritual :: "'a \<Rightarrow> bool"
    and labor :: "'a"
  assumes "caresForTemporal labor"
    "\<not> displacesSpiritual labor"
  shows "\<not> (\<forall> a. caresForTemporal a \<longrightarrow> displacesSpiritual a)"
  using assms by (rule the_laborers_moderate_concern_for_bread_fits_the_earlier_example_of_due_temporal_care)

lemma an_intention_can_take_a_temporal_thing_as_an_instrument_while_retaining_beatitude_as_its_ultimate_end:
  fixes immediateObject finalObject :: "'a \<Rightarrow> 'g"
    and petition :: "'a"
    and bread beatitude :: "'g"
  assumes "immediateObject petition = bread"
    "finalObject petition = beatitude"
    "bread \<noteq> beatitude"
  shows "immediateObject petition \<noteq> finalObject petition"
  using assms by metis

lemma the_condition_about_salvation_can_rule_out_granting_a_requested_temporal_good_in_a_harmful_circumstance:
  fixes helpsSalvation conditionRequestsGrant :: "'c \<Rightarrow> bool"
    and harmful :: "'c"
  assumes "\<not> helpsSalvation harmful"
    "\<forall> c. conditionRequestsGrant c \<longrightarrow> helpsSalvation c"
  shows "\<not> conditionRequestsGrant harmful"
  using assms by blast

end
