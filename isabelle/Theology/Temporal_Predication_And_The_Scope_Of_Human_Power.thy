theory Temporal_Predication_And_The_Scope_Of_Human_Power
  imports Lombard_Fullness_And_Scope_Of_Wisdom_Arguments Active_Power_In_Christ
begin

lemma a_temporal_reception_ascribed_to_the_man_reaches_the_soul_only_under_a_transfer_to_his_chief_part:
  fixes man soul :: "'s"
    and receivesPower :: "'s \<Rightarrow> bool"
    and chiefPart :: "'s \<Rightarrow> 's \<Rightarrow> bool"
  assumes "receivesPower man"
    "chiefPart soul man"
    "\<forall> p s. chiefPart p s \<longrightarrow> receivesPower s \<longrightarrow> receivesPower p"
  shows "receivesPower soul"
  using assms by blast

lemma temporal_attribution_to_the_man_requires_neither_a_second_omnipotence_nor_a_new_power_of_the_person:
  fixes early late :: "'t"
    and man word :: "'p"
    and powerOf :: "'p \<Rightarrow> 'w"
    and omnipotent human :: "'t \<Rightarrow> bool"
  assumes "\<forall> t. omnipotent t"
    "\<not> human early"
    "human late"
    "man = word"
  shows "(human late \<and> omnipotent late) \<and> \<not> (\<not> omnipotent early \<and> omnipotent late) \<and> powerOf man = powerOf word"
proof -
  have h: "((\<not> (human early \<and> omnipotent early)) \<and> (human late \<and> omnipotent late)) \<and> \<not> (\<not> omnipotent early \<and> omnipotent late)"
    by (rule a_newly_true_human_description_of_the_omnipotent_person_does_not_require_new_possession_of_omnipotence[OF assms(1,2,3)])
  from h assms(4) show ?thesis by metis
qed

lemma matching_the_scope_of_divine_vision_confers_omnipotence_only_on_a_transfer_from_known_object_to_producible_effect:
  fixes possible known producible :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. possible e \<longrightarrow> known e"
    "\<forall> e. known e \<longrightarrow> producible e"
  shows "\<forall> e. possible e \<longrightarrow> producible e"
  using assms by blast

lemma speculative_knowledge_of_every_item_would_yield_its_production_if_the_practical_and_speculative_ranges_coincided:
  fixes speculative practical canMake :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. speculative e"
    "\<forall> e. speculative e \<longrightarrow> practical e"
    "\<forall> e. practical e \<longrightarrow> canMake e"
  shows "\<forall> e. canMake e"
  using assms by blast

lemma the_exodus_name_excludes_native_omnipotence_from_a_soul_that_remains_created:
  fixes god soul :: "'a"
    and bearsName omnipotent created :: "'a \<Rightarrow> bool"
  assumes "bearsName god"
    "\<forall> a. bearsName a \<longrightarrow> omnipotent a"
    "\<forall> a. omnipotent a \<longrightarrow> \<not> created a"
    "created soul"
  shows "omnipotent god \<and> \<not> omnipotent soul"
  using assms by blast

lemma all_authority_in_heaven_and_earth_implies_power_in_the_soul_over_every_change_only_on_two_interpretive_transfers:
  fixes inCreation underAuthority :: "'c \<Rightarrow> bool"
    and changeOf :: "'e \<Rightarrow> 'c"
    and soulCan :: "'e \<Rightarrow> bool"
  assumes "\<forall> c. inCreation c"
    "\<forall> c. inCreation c \<longrightarrow> underAuthority c"
    "\<forall> e. underAuthority (changeOf e) \<longrightarrow> soulCan e"
  shows "\<forall> e. soulCan e"
  using assms by blast

lemma a_power_known_to_angels_earlier_and_to_people_later_need_not_first_be_given_when_it_is_publicly_announced:
  fixes before after :: "'t"
    and possessed angelsKnow peopleKnow :: "'t \<Rightarrow> bool"
  assumes "possessed before"
    "angelsKnow before"
    "peopleKnow after"
    "possessed before \<longrightarrow> possessed after"
  shows "(angelsKnow before \<and> peopleKnow after \<and> possessed after) \<and> \<not> (\<not> possessed before \<and> possessed after)"
  using assms by blast

lemma ranking_the_soul_above_every_created_mover_reaches_universal_change_only_if_some_created_mover_can_make_each_change:
  fixes soul :: "'a"
    and created :: "'a \<Rightarrow> bool"
    and can :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "\<forall> e. \<exists> a. created a \<and> can a e"
    "\<forall> a e. created a \<longrightarrow> can a e \<longrightarrow> can soul e"
  shows "\<forall> e. can soul e"
  using assms by blast

lemma the_full_gift_of_miracles_implies_power_over_every_change_if_the_miraculous_range_is_unrestricted:
  fixes celestial :: "'e"
    and miracle soulCan :: "'e \<Rightarrow> bool"
  assumes "miracle celestial"
    "miracle celestial \<longrightarrow> (\<forall> e. miracle e)"
    "\<forall> e. miracle e \<longrightarrow> soulCan e"
  shows "\<forall> e. soulCan e"
  using assms by blast

lemma communicating_the_gift_to_the_twelve_does_not_make_an_instrument_the_principal_source_of_miracles:
  fixes christ disciple :: "'a"
    and gives :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and worksByGod nativeSource :: "'a \<Rightarrow> bool"
  assumes "gives christ disciple"
    "\<forall> p. gives christ p \<longrightarrow> worksByGod p"
    "\<forall> p. worksByGod p \<longrightarrow> \<not> nativeSource p"
  shows "(gives christ disciple \<and> worksByGod disciple) \<and> \<not> nativeSource disciple"
  using assms by blast

lemma the_argument_from_hebrews_reserves_unlimited_transmutation_to_the_one_who_sustains_all_things:
  fixes god soul :: "'a"
    and sustains changesAll :: "'a \<Rightarrow> bool"
  assumes "sustains god"
    "\<forall> x. sustains x \<longrightarrow> x = god"
    "\<forall> x. changesAll x \<longrightarrow> sustains x"
    "soul \<noteq> god"
  shows "sustains god \<and> \<not> changesAll soul"
  using assms by blast

lemma all_actual_sufferings_being_voluntary_entails_mastery_of_every_possible_bodily_state_only_under_a_scope_extension:
  fixes actual willed possible achievable :: "'d \<Rightarrow> bool"
  assumes "\<forall> d. actual d \<longrightarrow> willed d"
    "(\<forall> d. actual d \<longrightarrow> willed d) \<longrightarrow> (\<forall> d. possible d \<longrightarrow> achievable d)"
  shows "\<forall> d. possible d \<longrightarrow> achievable d"
  using assms by blast

lemma the_divine_will_can_permit_the_flesh_to_undergo_its_own_passions_without_making_each_an_act_of_human_command:
  fixes hunger :: "'e"
    and natural permitted undergone humanCommand :: "'e \<Rightarrow> bool"
  assumes "natural hunger"
    "permitted hunger"
    "\<forall> e. natural e \<longrightarrow> permitted e \<longrightarrow> undergone e"
    "\<not> humanCommand hunger"
  shows "(undergone hunger \<and> permitted hunger) \<and> \<not> (\<forall> e. undergone e \<longrightarrow> humanCommand e)"
  using assms by blast

lemma the_comparison_with_adam_gives_omnipotence_only_if_protection_from_harm_means_command_of_all_transformations:
  fixes adam christ :: "'p"
    and safeguarded controlsAll :: "'p \<Rightarrow> bool"
  assumes "safeguarded adam"
    "safeguarded adam \<longrightarrow> safeguarded christ"
    "\<forall> p. safeguarded p \<longrightarrow> controlsAll p"
  shows "controlsAll christ"
  using assms by blast

lemma greater_imaginative_strength_entails_universal_bodily_effects_only_if_no_kind_of_effect_remains_outside_its_reach:
  fixes susceptible alterable :: "'d \<Rightarrow> bool"
    and perfectImagination :: "bool"
  assumes "perfectImagination"
    "perfectImagination \<longrightarrow> (\<forall> d. susceptible d)"
    "\<forall> d. susceptible d \<longrightarrow> alterable d"
  shows "\<forall> d. alterable d"
  using assms by blast

lemma an_imagined_movement_can_affect_the_body_without_the_shape_of_a_hand_being_subject_to_the_same_faculty:
  fixes movement handShape :: "'d"
    and related alteredByImage :: "'d \<Rightarrow> bool"
  assumes "related movement \<and> alteredByImage movement"
    "\<not> related handShape"
    "\<forall> d. alteredByImage d \<longrightarrow> related d"
  shows "(alteredByImage movement \<and> \<not> alteredByImage handShape) \<and> movement \<noteq> handShape"
  using assms by blast

lemma natural_growth_beyond_the_command_of_reason_exhibits_a_limit_of_native_control_in_a_true_human_body:
  fixes growth :: "'e"
    and natural subjectToCommand :: "'e \<Rightarrow> bool"
    and sharesHumanCondition :: "bool"
  assumes "sharesHumanCondition"
    "natural growth"
    "sharesHumanCondition \<longrightarrow> (\<forall> e. natural e \<longrightarrow> \<not> subjectToCommand e)"
  shows "\<exists> e. natural e \<and> \<not> subjectToCommand e"
  using assms by blast

lemma reading_marks_failure_to_remain_hidden_as_a_frustrated_personal_purpose_yields_a_counterexample_to_unrestricted_execution:
  fixes secrecy :: "'e"
    and intends accomplished :: "'e \<Rightarrow> bool"
  assumes "intends secrecy"
    "\<not> accomplished secrecy"
  shows "\<not> (\<forall> e. intends e \<longrightarrow> accomplished e)"
  using assms by blast

lemma the_gentile_womans_approach_can_be_welcomed_while_a_prior_mission_of_public_proclamation_is_withheld:
  fixes preaching approach :: "'e"
    and willed occurs :: "'e \<Rightarrow> bool"
  assumes "\<not> willed preaching"
    "willed approach"
    "occurs approach"
    "\<not> occurs preaching"
  shows "(willed approach \<and> occurs approach) \<and> (\<not> willed preaching \<and> \<not> occurs preaching) \<and> preaching \<noteq> approach"
  using assms by blast

lemma a_request_for_silence_violated_by_its_addressees_is_a_frustrated_absolutely_willed_end_only_if_every_command_has_that_force:
  fixes silence :: "'e"
    and commanded absolutelyWilled fulfilled :: "'e \<Rightarrow> bool"
  assumes "commanded silence \<and> \<not> fulfilled silence"
    "\<forall> e. commanded e \<longrightarrow> absolutelyWilled e"
  shows "\<exists> e. absolutelyWilled e \<and> \<not> fulfilled e"
  using assms by blast

lemma refusing_human_glory_can_be_exemplified_even_when_disclosure_of_the_work_benefits_others:
  fixes glory goodOfHearers :: "'e"
    and refused willed :: "'e \<Rightarrow> bool"
  assumes "refused glory"
    "willed goodOfHearers"
    "\<forall> e. refused e \<longrightarrow> \<not> willed e"
  shows "(refused glory \<and> willed goodOfHearers) \<and> glory \<noteq> goodOfHearers"
  using assms by blast

lemma a_prayer_for_action_entails_inability_to_act_only_if_all_petitions_presuppose_such_inability:
  fixes deed :: "'e"
    and asks intends canDo :: "'e \<Rightarrow> bool"
  assumes "asks deed \<and> intends deed"
    "\<forall> e. asks e \<longrightarrow> \<not> canDo e"
  shows "\<exists> e. intends e \<and> \<not> canDo e"
  using assms by blast

lemma a_human_act_depending_on_god_can_be_both_prayed_for_and_performed_by_the_petitioner:
  fixes deed :: "'e"
    and humanAct depends prayed performed :: "'e \<Rightarrow> bool"
  assumes "humanAct deed"
    "\<forall> e. humanAct e \<longrightarrow> depends e"
    "\<forall> e. depends e \<longrightarrow> prayed e"
    "performed deed"
  shows "(prayed deed \<and> performed deed) \<and> \<not> (\<forall> e. prayed e \<longrightarrow> \<not> performed e)"
  using assms by blast

lemma the_questions_maxim_about_the_saviors_will_excludes_willing_what_is_known_not_to_be_due:
  fixes judgedUndue willed fulfilled :: "'e \<Rightarrow> bool"
  assumes "\<forall> e. judgedUndue e \<longrightarrow> \<not> willed e"
    "\<forall> e. willed e \<longrightarrow> fulfilled e"
  shows "\<forall> e. willed e \<longrightarrow> fulfilled e \<and> \<not> judgedUndue e"
  using assms by blast

end
