theory What_Experience_Can_Forecast_And_How_Prophecy_Is_Received_Disputed
  imports Sources_Of_Prophecy Aquinas_SpiritualMinistry The_Prophets_Community_Conditional_Warnings_And_The_Scope_Of_Necessity_Disputed
begin

lemma a_natural_capacity_to_notice_signs_does_not_identify_the_particular_future_among_histories_sharing_those_signs:
  fixes observed :: "'w \<Rightarrow> 'e"
    and outcome :: "'w \<Rightarrow> bool"
    and one other :: "'w"
  assumes "observed one = observed other"
    "outcome one \<noteq> outcome other"
  shows "\<not> determined_by observed outcome"
  by (rule natural_observation_cannot_guarantee_a_contingent_outcome_when_the_causes_underdescribe_it[where cause=observed and outcome=outcome and first=one and second=other, OF assms])

lemma keener_waking_judgment_does_not_entail_greater_sensitivity_to_every_slight_impression:
  fixes strongerJudgment moreReceptive :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and awake asleep :: "'s"
  assumes "strongerJudgment awake asleep"
    "moreReceptive asleep awake"
    "\<forall> a b. moreReceptive a b \<longrightarrow> \<not> moreReceptive b a"
  shows "\<not> (\<forall> a b. strongerJudgment a b \<longrightarrow> moreReceptive a b)"
  using assms by blast

lemma an_animals_response_to_signs_of_weather_does_not_establish_knowledge_of_an_event_apart_from_its_causes:
  fixes respondsToCue anticipates byVision :: "'a \<Rightarrow> bool"
    and gathering :: "'a"
  assumes "respondsToCue gathering \<and> anticipates gathering"
    "\<not> byVision gathering"
  shows "(\<exists> a. respondsToCue a \<and> anticipates a) \<and> \<not> (\<forall> a. anticipates a \<longrightarrow> byVision a)"
  using assms by blast

lemma a_need_for_prophetic_guidance_in_worship_does_not_imply_that_nature_supplies_it_without_grace:
  fixes needed naturalEnd suppliedByNature :: "'g \<Rightarrow> bool"
    and guidance :: "'g"
  assumes "needed guidance"
    "\<forall> g. needed g \<longrightarrow> naturalEnd g \<longrightarrow> suppliedByNature g"
    "\<not> suppliedByNature guidance"
  shows "\<not> naturalEnd guidance \<and> \<not> (\<forall> g. needed g \<longrightarrow> suppliedByNature g)"
  using assms by blast

lemma peters_account_of_inspired_speech_denies_a_prophecy_originating_simply_in_the_prophets_own_will:
  fixes spokenByPerson movedBySpirit initiatedByChoice :: "'u \<Rightarrow> bool"
    and utterance :: "'u"
  assumes "spokenByPerson utterance \<and> movedBySpirit utterance"
    "\<not> initiatedByChoice utterance"
  shows "(\<exists> u. spokenByPerson u \<and> movedBySpirit u) \<and> \<not> (\<forall> u. spokenByPerson u \<longrightarrow> initiatedByChoice u)"
  using assms by blast

lemma gregorys_two_explanations_leave_the_source_of_an_anticipation_underdetermined_by_withdrawal_from_external_sense:
  fixes withdrawn naturalCue higherSource :: "'a \<Rightarrow> bool"
    and natural prophetic :: "'a"
  assumes "withdrawn natural \<and> naturalCue natural \<and> \<not> higherSource natural"
    "withdrawn prophetic \<and> higherSource prophetic"
  shows "(\<exists> a. withdrawn a \<and> higherSource a) \<and> \<not> (\<forall> a. withdrawn a \<longrightarrow> higherSource a)"
  using assms by blast

lemma gregorys_and_aristotles_discussion_of_sleep_compares_impression_and_judgment_on_two_distinct_scales:
  fixes strongerJudgment moreReceptive :: "'s \<Rightarrow> 's \<Rightarrow> bool"
    and awake asleep :: "'s"
  assumes "strongerJudgment awake asleep"
    "moreReceptive asleep awake"
    "\<forall> a b. moreReceptive a b \<longrightarrow> \<not> moreReceptive b a"
  shows "\<not> (\<forall> a b. strongerJudgment a b \<longrightarrow> moreReceptive a b)"
  by (rule keener_waking_judgment_does_not_entail_greater_sensitivity_to_every_slight_impression[where strongerJudgment=strongerJudgment and moreReceptive=moreReceptive and awake=awake and asleep=asleep, OF assms])

lemma the_natural_impressions_to_which_aquinas_attributes_an_animals_behavior_do_not_determine_every_future_outcome:
  fixes observed :: "'w \<Rightarrow> 'e"
    and outcome :: "'w \<Rightarrow> bool"
    and one other :: "'w"
  assumes "observed one = observed other"
    "outcome one \<noteq> outcome other"
  shows "\<not> determined_by observed outcome"
  by (rule natural_observation_cannot_guarantee_a_contingent_outcome_when_the_causes_underdescribe_it[where cause=observed and outcome=outcome and first=one and second=other, OF assms])

lemma a_peoples_need_for_direction_in_worship_can_extend_beyond_natures_unassisted_capacity:
  fixes needed naturalEnd suppliedByNature :: "'g \<Rightarrow> bool"
    and guidance :: "'g"
  assumes "needed guidance"
    "\<forall> g. needed g \<longrightarrow> naturalEnd g \<longrightarrow> suppliedByNature g"
    "\<not> suppliedByNature guidance"
  shows "\<not> naturalEnd guidance \<and> \<not> (\<forall> g. needed g \<longrightarrow> suppliedByNature g)"
  by (rule a_need_for_prophetic_guidance_in_worship_does_not_imply_that_nature_supplies_it_without_grace[where needed=needed and naturalEnd=naturalEnd and suppliedByNature=suppliedByNature and guidance=guidance, OF assms])

lemma one_divine_wisdom_can_make_friends_and_prophets_without_producing_both_effects_in_the_same_manner:
  fixes origin :: "'g \<Rightarrow> 's"
    and mediated :: "'g \<Rightarrow> bool"
    and charity prophecy :: "'g"
    and god :: "'s"
  assumes "origin charity = god \<and> origin prophecy = god"
    "\<not> mediated charity \<and> mediated prophecy"
  shows "origin charity = origin prophecy \<and> \<not> (\<forall> x y. origin x = origin y \<longrightarrow> (mediated x \<longleftrightarrow> mediated y))"
  using assms by metis

lemma assigning_the_charism_to_the_holy_spirit_does_not_exclude_a_created_minister_of_the_same_gift:
  fixes divine prophetic :: "'g \<Rightarrow> bool"
    and transmits :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "prophetic gift"
    "\<forall> g. prophetic g \<longrightarrow> divine g"
    "\<forall> g. divine g \<longrightarrow> (\<exists> a. transmits a g)"
  shows "divine gift \<and> (\<exists> a. transmits a gift)"
  by (rule angelic_mediation_preserves_the_divine_source_of_prophecy[where divine=divine and prophetic=prophetic and transmits=transmits and gift=gift, OF assms])

lemma calling_a_revelation_divine_identifies_its_principal_source_without_denominating_it_from_every_intermediate_minister:
  fixes divine prophetic :: "'g \<Rightarrow> bool"
    and transmits :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "prophetic gift"
    "\<forall> g. prophetic g \<longrightarrow> divine g"
    "\<forall> g. divine g \<longrightarrow> (\<exists> a. transmits a g)"
  shows "divine gift \<and> (\<exists> a. transmits a gift)"
  by (rule assigning_the_charism_to_the_holy_spirit_does_not_exclude_a_created_minister_of_the_same_gift[where divine=divine and prophetic=prophetic and transmits=transmits and gift=gift, OF assms])

lemma dionysiuss_testimony_to_divine_visions_received_through_heavenly_powers_supplies_a_case_of_mediation:
  fixes divine prophetic :: "'v \<Rightarrow> bool"
    and mediatedBy :: "'v \<Rightarrow> 'a \<Rightarrow> bool"
    and vision :: "'v"
    and angel :: "'a"
  assumes "divine vision \<and> mediatedBy vision angel"
    "prophetic vision"
  shows "(\<exists> v a. divine v \<and> prophetic v \<and> mediatedBy v a) \<and> \<not> (\<forall> v. prophetic v \<longrightarrow> (\<forall> a. \<not> mediatedBy v a))"
  using assms by blast

lemma the_divine_friending_of_the_will_and_the_ministry_of_an_angel_to_the_intellect_have_distinct_recipients:
  fixes human :: "'p"
    and mystery :: "'c"
    and strengthened :: "'p \<Rightarrow> bool"
    and sensible receives :: "'p \<Rightarrow> 'c \<Rightarrow> bool"
    and immediatelyMovesWill :: "bool"
  assumes "strengthened human"
    "sensible human mystery"
    "\<forall> p c. strengthened p \<longrightarrow> sensible p c \<longrightarrow> receives p c"
    "\<not> immediatelyMovesWill"
  shows "receives human mystery \<and> \<not> immediatelyMovesWill"
proof
 show "receives human mystery" by (rule human_illumination_requires_a_mode_proportioned_to_human_reception[where human=human and mystery=mystery and strengthened=strengthened and offeredInSensibleLikeness=sensible and receives=receives, OF assms(1-3)])
 show "\<not> immediatelyMovesWill" by (rule assms(4))
qed

lemma pauls_attribution_of_the_charisms_to_the_spirit_specifies_a_first_principle:
  fixes divine prophetic :: "'g \<Rightarrow> bool"
    and transmits :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and gift :: "'g"
  assumes "prophetic gift"
    "\<forall> g. prophetic g \<longrightarrow> divine g"
    "\<forall> g. divine g \<longrightarrow> (\<exists> a. transmits a g)"
  shows "divine gift \<and> (\<exists> a. transmits a gift)"
  by (rule assigning_the_charism_to_the_holy_spirit_does_not_exclude_a_created_minister_of_the_same_gift[where divine=divine and prophetic=prophetic and transmits=transmits and gift=gift, OF assms])

lemma an_instrumental_act_can_be_ascribed_to_the_principal_agent_in_whose_power_the_instrument_acts:
  fixes acts :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and serves :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and attributed :: "'g \<Rightarrow> 'a \<Rightarrow> bool"
    and angel god :: "'a"
    and message :: "'g"
  assumes "acts angel message \<and> serves angel god"
    "\<forall> a g p. acts a g \<longrightarrow> serves a p \<longrightarrow> attributed g p"
    "angel \<noteq> god"
  shows "attributed message god \<and> (\<exists> a. acts a message \<and> a \<noteq> god)"
  using assms by blast

lemma the_source_of_amoss_pastoral_imagery_does_not_determine_the_source_of_his_prophetic_message:
  fixes image :: "'u \<Rightarrow> 'i"
    and message :: "'u \<Rightarrow> 'c"
    and shepherd sailor :: "'u"
  assumes "image shepherd \<noteq> image sailor"
    "message shepherd = message sailor"
  shows "\<not> (\<forall> x y. message x = message y \<longrightarrow> image x = image y)"
  using assms by blast

lemma the_inference_from_an_acquired_science_to_a_prophecy_requires_the_same_constraint_on_their_causes:
  fixes prior ready receives :: "'p \<Rightarrow> bool"
    and recipient :: "'p"
  assumes "\<not> prior recipient"
    "ready recipient"
    "receives recipient"
  shows "\<exists> p. receives p \<and> ready p \<and> \<not> prior p"
  by (rule a_disposition_given_together_with_a_gift_need_not_preexist_it[where preparedEarlier=prior and disposedOnReception=ready and receivesGift=receives and recipient=recipient, OF assms])

lemma a_condition_that_blocks_reception_while_it_lasts_need_not_prevent_reception_after_its_removal:
  fixes impeded receives :: "'t \<Rightarrow> bool"
    and before after :: "'t"
  assumes "impeded before"
    "\<forall> t. impeded t \<longrightarrow> \<not> receives t"
    "receives after"
  shows "\<not> receives before \<and> \<not> impeded after \<and> before \<noteq> after"
  using assms by metis

lemma gregorys_psalmist_and_gatherer_of_sycamores_show_why_prior_profession_is_an_inadequate_criterion_of_prophecy:
  fixes priorPreparation ready receives :: "'p \<Rightarrow> bool"
    and herdsman :: "'p"
  assumes "\<not> priorPreparation herdsman"
    "ready herdsman"
    "receives herdsman"
  shows "\<exists> p. receives p \<and> ready p \<and> \<not> priorPreparation p"
  by (rule the_inference_from_an_acquired_science_to_a_prophecy_requires_the_same_constraint_on_their_causes[where prior=priorPreparation and ready=ready and receives=receives and recipient=herdsman, OF assms])

lemma changing_the_similitude_need_not_change_the_truth_disclosed_in_prophecy:
  fixes image :: "'u \<Rightarrow> 'i"
    and message :: "'u \<Rightarrow> 'c"
    and pastoral maritime :: "'u"
  assumes "image pastoral \<noteq> image maritime"
    "message pastoral = message maritime"
  shows "\<not> (\<forall> x y. message x = message y \<longrightarrow> image x = image y)"
  by (rule the_source_of_amoss_pastoral_imagery_does_not_determine_the_source_of_his_prophetic_message[where image=image and message=message and shepherd=pastoral and sailor=maritime, OF assms])

lemma the_natural_requirement_of_disposed_matter_cannot_be_extended_to_every_gift_when_its_cause_can_also_dispose_the_recipient:
  fixes prior ready receives :: "'p \<Rightarrow> bool"
    and prophet :: "'p"
  assumes "\<not> prior prophet"
    "ready prophet"
    "receives prophet"
  shows "\<not> (\<forall> p. receives p \<longrightarrow> prior p) \<and> (\<exists> p. receives p \<and> ready p \<and> \<not> prior p)"
proof
 from assms(1,3) show "\<not>(\<forall>p. receives p \<longrightarrow> prior p)" by blast
 show "\<exists>p. receives p \<and> ready p \<and> \<not> prior p" by (rule the_inference_from_an_acquired_science_to_a_prophecy_requires_the_same_constraint_on_their_causes[where prior=prior and ready=ready and receives=receives and recipient=prophet, OF assms])
qed

lemma an_antecedent_impediment_may_be_removed_before_the_actual_reception_it_would_prevent:
  fixes impeded receives :: "'t \<Rightarrow> bool"
    and before after :: "'t"
  assumes "impeded before"
    "\<forall> t. impeded t \<longrightarrow> \<not> receives t"
    "receives after"
  shows "\<not> receives before \<and> \<not> impeded after \<and> before \<noteq> after"
  by (rule a_condition_that_blocks_reception_while_it_lasts_need_not_prevent_reception_after_its_removal[where impeded=impeded and receives=receives and before=before and after=after, OF assms])

end
