theory The_Principal_Giver_And_The_Preparation_Of_The_Recipient
  imports Instrumental_Operation_And_The_Presence_Of_Grace Moral_Cause_Of_Grace The_Five_Effects_Of_Grace_And_The_Nine_Gifts_Of_Service
begin

lemma johns_attribution_of_grace_to_jesus_christ_does_not_specify_a_created_nature_as_an_independent_principal:
  fixes humanity :: "'n"
    and christ :: "'p"
    and possesses :: "'p \<Rightarrow> 'n \<Rightarrow> bool"
    and givesGrace :: "'p \<Rightarrow> bool"
    and principallyCauses :: "'n \<Rightarrow> bool"
  assumes "givesGrace christ"
    "possesses christ humanity"
    "\<forall> p n. givesGrace p \<longrightarrow> possesses p n \<longrightarrow> principallyCauses n"
  shows "principallyCauses humanity"
  using assms by blast

lemma the_humanity_as_an_organ_can_be_salutary_through_the_power_of_the_divinity_to_which_it_is_united:
  fixes humanity divinity :: "'n"
    and deed :: "'a"
    and performs empoweredBy :: "'n \<Rightarrow> 'a \<Rightarrow> bool"
    and derivesPower :: "'n \<Rightarrow> 'n \<Rightarrow> bool"
    and salutary :: "'a \<Rightarrow> bool"
  assumes "performs humanity deed"
    "derivesPower humanity divinity"
    "empoweredBy divinity deed"
    "\<forall> n d a. performs n a \<longrightarrow> derivesPower n d \<longrightarrow> empoweredBy d a \<longrightarrow> salutary a"
  shows "performs humanity deed \<and> salutary deed"
  using assms by blast

lemma a_visible_element_can_have_a_real_causal_role_without_settling_whether_it_is_a_principal_cause:
  fixes rite :: "'g"
    and visible causes principallyCauses :: "'g \<Rightarrow> bool"
  assumes "visible rite \<and> causes rite"
    "\<forall> g. visible g \<longrightarrow> causes g \<longrightarrow> principallyCauses g"
  shows "principallyCauses rite"
  using assms by blast

lemma the_washing_in_john_three_can_be_instrumental_without_making_every_visible_washing_a_principal_source_of_grace:
  fixes sacramental ordinary :: "'u"
    and washes underSpirit cleanses :: "'u \<Rightarrow> bool"
  assumes "washes sacramental \<and> underSpirit sacramental"
    "\<forall> u. washes u \<longrightarrow> underSpirit u \<longrightarrow> cleanses u"
    "washes ordinary \<and> \<not> cleanses ordinary"
  shows "(underSpirit sacramental \<and> cleanses sacramental) \<and> \<not> (\<forall> u. washes u \<longrightarrow> cleanses u)"
proof -
  note washing = the_proper_operation_of_an_instrument_is_required_for_the_further_operation_under_the_principal[where sacramental=sacramental and ordinary=ordinary and washesBody=washes and underDivineMotion=underSpirit and cleansesSoul=cleanses, OF assms]
  from washing assms(1) show ?thesis by blast
qed

lemma equating_all_angelic_illumination_with_justification_would_exclude_the_distinction_between_instruction_and_infusion:
  fixes angel :: "'a"
    and learner :: "'p"
    and illuminates justifies :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "illuminates angel learner"
    "\<forall> a p. illuminates a p \<longrightarrow> justifies a p"
  shows "justifies angel learner"
  using assms by blast

lemma angelic_instruction_can_impart_knowledge_to_a_lower_intellect_without_principally_justifying_its_recipient:
  fixes angel god :: "'a"
    and learner :: "'p"
    and instructs receivesTeaching principalJustifier :: "'a \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "instructs angel learner"
    "\<forall> a p. instructs a p \<longrightarrow> receivesTeaching a p"
    "\<forall> a p. principalJustifier a p \<longrightarrow> a = god"
    "angel \<noteq> god"
  shows "receivesTeaching angel learner \<and> \<not> principalJustifier angel learner"
  using assms by blast

lemma the_psalm_assigns_both_grace_and_glory_to_the_lord_while_exclusivity_of_principal_causation_requires_a_further_premise:
  fixes lord :: "'a"
    and grace glory :: "'g"
    and gives :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
    and principal :: "'a \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "gives lord grace \<and> gives lord glory"
    "\<forall> a. principal a grace \<longrightarrow> a = lord"
  shows "(gives lord grace \<and> gives lord glory) \<and> \<not> (\<exists> a. principal a grace \<and> a \<noteq> lord)"
  using assms by blast

lemma a_creaturely_instrument_and_the_principal_source_of_participation_in_divine_life_have_different_powers:
  fixes instrument :: "'a"
    and created canCommunicate principal serves :: "'a \<Rightarrow> bool"
  assumes "created instrument"
    "\<forall> a. created a \<longrightarrow> \<not> canCommunicate a"
    "\<forall> a. principal a \<longrightarrow> canCommunicate a"
    "serves instrument"
  shows "(serves instrument \<and> \<not> principal instrument) \<and> \<not> (\<forall> a. serves a \<longrightarrow> principal a)"
proof -
  note n = no_created_agent_principally_causes_participation_in_divine_nature[where created=created and canCommunicateDivineNature=canCommunicate and causesGracePrincipally=principal and a=instrument, OF assms(1-3)]
  from n assms(4) show ?thesis by blast
qed

lemma preparation_would_make_grace_a_wage_only_if_every_preparatory_operation_earned_what_it_prepares_to_receive:
  fixes disciple :: "'p"
    and prepares deservesGift gratuitouslyReceives :: "'p \<Rightarrow> bool"
  assumes "prepares disciple"
    "\<forall> p. prepares p \<longrightarrow> deservesGift p"
    "\<forall> p. deservesGift p \<longrightarrow> \<not> gratuitouslyReceives p"
  shows "\<not> gratuitouslyReceives disciple"
  using assms by blast

lemma preparation_concurrent_with_grace_may_merit_future_glory_while_earlier_incomplete_preparation_has_no_such_merit:
  fixes earlier infusion :: "'s"
    and grace glory :: "'g"
    and has merits :: "'s \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<not> has earlier grace"
    "\<forall> s g. merits s g \<longrightarrow> has s grace"
    "has infusion grace \<and> merits infusion glory"
    "\<not> merits infusion grace"
  shows "(\<not> merits earlier grace \<and> \<not> merits earlier glory) \<and> (has infusion grace \<and> merits infusion glory \<and> \<not> merits infusion grace)"
  using assms by blast

lemma pauls_earlier_hostility_is_a_counterexample_to_preparation_only_if_it_still_excludes_disposition_at_the_instant_of_reception:
  fixes paul :: "'p"
    and hostileBefore preparedAtGift recipient :: "'p \<Rightarrow> bool"
  assumes "hostileBefore paul"
    "recipient paul"
    "\<forall> p. hostileBefore p \<longrightarrow> \<not> preparedAtGift p"
  shows "\<not> (\<forall> p. recipient p \<longrightarrow> preparedAtGift p)"
  using assms by blast

lemma a_rapid_change_from_hostility_to_learning_can_supply_preparation_at_reception_without_an_earlier_period_of_conversion:
  fixes paul :: "'p"
    and hostileBefore learnsAtGift comes disposed :: "'p \<Rightarrow> bool"
  assumes "hostileBefore paul \<and> learnsAtGift paul"
    "\<forall> p. learnsAtGift p \<longrightarrow> comes p"
    "\<forall> p. comes p \<longrightarrow> disposed p"
  shows "(hostileBefore paul \<and> disposed paul) \<and> \<not> (\<forall> p. hostileBefore p \<longrightarrow> \<not> disposed p)"
  using assms by blast

lemma the_analogy_with_creation_excludes_a_disposition_supplied_independently_only_if_preparing_and_presupposing_are_distinguished:
  fixes giver :: "'a"
    and needsIndependentMatter needsDisposition :: "'a \<Rightarrow> bool"
  assumes "\<not> needsIndependentMatter giver"
    "\<forall> a. needsDisposition a \<longrightarrow> needsIndependentMatter a"
  shows "\<not> needsDisposition giver"
  using assms by blast

lemma the_agent_can_produce_the_very_disposition_required_by_the_form_conferred:
  fixes disciple :: "'p"
    and receives disposed preparedByGiver suppliedIndependently :: "'p \<Rightarrow> bool"
  assumes "receives disciple"
    "\<forall> p. receives p \<longrightarrow> disposed p"
    "\<forall> p. receives p \<longrightarrow> preparedByGiver p"
    "\<forall> p. preparedByGiver p \<longrightarrow> \<not> suppliedIndependently p"
  shows "(disposed disciple \<and> preparedByGiver disciple) \<and> \<not> suppliedIndependently disciple"
  using assms by blast

lemma the_prophetic_commands_to_prepare_ones_heart_address_a_recipient_whose_preparation_can_be_an_act_of_will:
  fixes hearer :: "'p"
    and summoned owesPreparation autonomous :: "'p \<Rightarrow> bool"
  assumes "summoned hearer"
    "\<forall> p. summoned p \<longrightarrow> owesPreparation p"
    "\<not> autonomous hearer"
  shows "owesPreparation hearer \<and> \<not> (\<forall> p. owesPreparation p \<longrightarrow> autonomous p)"
  using assms by blast

lemma the_disposition_required_by_an_abiding_gift_can_be_a_free_act_originating_in_a_prior_divine_movement:
  fixes disciple :: "'p"
    and receivesHabit prepares free turns moved initiatedWithoutMotion :: "'p \<Rightarrow> bool"
  assumes "receivesHabit disciple"
    "\<forall> p. receivesHabit p \<longrightarrow> prepares p"
    "\<forall> p. prepares p \<longrightarrow> free p"
    "\<forall> p. prepares p \<longrightarrow> turns p"
    "\<forall> p. turns p \<longrightarrow> moved p"
    "\<forall> p. moved p \<longrightarrow> \<not> initiatedWithoutMotion p"
  shows "(free disciple \<and> moved disciple) \<and> \<not> initiatedWithoutMotion disciple"
proof -
  from assms(1,2) have p: "prepares disciple" by blast
  note fm = preparation_can_be_both_free_and_divinely_moved[where prepares=prepares and freelyActs=free and turnsToGod=turns and divinelyMoved=moved and a=disciple, OF p assms(3-5)]
  from fm assms(6) show ?thesis by blast
qed

lemma reception_of_the_one_who_takes_refuge_follows_if_a_refusal_would_contradict_divine_justice:
  fixes seeker :: "'p"
    and flees received refusalUnjust :: "'p \<Rightarrow> bool"
  assumes "flees seeker"
    "\<forall> p. flees p \<longrightarrow> \<not> received p \<longrightarrow> refusalUnjust p"
    "\<not> refusalUnjust seeker"
  shows "received seeker"
  using assms by blast

lemma the_gloss_permits_a_meritorious_flight_already_formed_by_grace_and_an_earlier_flight_infallibly_moved_by_god:
  fixes seeker :: "'p"
    and priorGrace intended received :: "'p \<Rightarrow> bool"
  assumes "priorGrace seeker \<or> intended seeker"
    "\<forall> p. priorGrace p \<longrightarrow> received p"
    "\<forall> p. intended p \<longrightarrow> received p"
  shows "received seeker"
  using assms by blast

lemma the_demons_refusal_implies_that_acceptance_suffices_only_if_refusal_exhausts_all_explanations_of_nongiving:
  fixes willingPerson :: "'p"
    and refuses receives :: "'p \<Rightarrow> bool"
  assumes "\<not> refuses willingPerson"
    "\<forall> p. \<not> receives p \<longrightarrow> refuses p"
  shows "receives willingPerson"
  using assms by blast

lemma one_can_be_responsible_for_refusing_an_offered_gift_without_being_the_first_cause_of_the_gift_when_it_is_received:
  fixes refusing receptive :: "'p"
    and withholdsAssent lacksGift receives givenByGod :: "'p \<Rightarrow> bool"
  assumes "withholdsAssent refusing"
    "\<forall> p. withholdsAssent p \<longrightarrow> lacksGift p"
    "receives receptive"
    "\<forall> p. receives p \<longrightarrow> givenByGod p"
  shows "(withholdsAssent refusing \<and> lacksGift refusing) \<and> (receives receptive \<and> givenByGod receptive)"
  using assms by blast

lemma the_analogy_of_a_form_following_prepared_matter_yields_necessity_only_with_a_rule_transferring_necessity_to_free_bestowal:
  fixes matter person :: "'s"
    and disposed receives :: "'s \<Rightarrow> bool"
  assumes "disposed matter \<longrightarrow> receives matter"
    "(disposed matter \<longrightarrow> receives matter) \<longrightarrow> (disposed person \<longrightarrow> receives person)"
    "disposed person"
  shows "receives person"
  using assms by blast

lemma a_material_disposition_does_not_independently_produce_form_even_in_the_natural_analogy:
  fixes subject :: "'s"
    and disposed receives byActivePower :: "'s \<Rightarrow> bool"
  assumes "disposed subject"
    "receives subject"
    "\<forall> s. receives s \<longrightarrow> byActivePower s"
  shows "(disposed subject \<and> byActivePower subject) \<and> \<not> (receives subject \<and> \<not> byActivePower subject)"
  using assms by blast

lemma jeremiahs_potter_analogy_distinguishes_prepared_clay_from_an_entitlement_to_this_particular_form:
  fixes clay :: "'s"
    and intended alternate :: "'f"
    and disposedFor receives :: "'s \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "disposedFor clay intended"
    "receives clay alternate"
    "intended \<noteq> alternate"
    "\<forall> s f h. receives s f \<longrightarrow> receives s h \<longrightarrow> f = h"
  shows "disposedFor clay intended \<and> \<not> receives clay intended"
  using assms by blast

lemma the_infallibility_of_the_intended_gift_is_compatible_with_a_free_act_and_does_not_turn_bare_human_preparation_into_a_claim:
  fixes disciple :: "'p"
    and intended receives free coerced entitledByOwnPowers :: "'p \<Rightarrow> bool"
  assumes "intended disciple"
    "\<forall> p. intended p \<longrightarrow> receives p"
    "free disciple"
    "\<forall> p. coerced p \<longrightarrow> \<not> free p"
    "\<not> entitledByOwnPowers disciple"
  shows "(receives disciple \<and> \<not> coerced disciple) \<and> \<not> entitledByOwnPowers disciple"
proof -
  note gift = an_infallibly_intended_gift_need_not_be_coerced[where intendedGift=intended and receives=receives and free=free and coercion=coerced and a=disciple, OF assms(1-4)]
  from gift assms(5) show ?thesis by (rule conjI)
qed

end
