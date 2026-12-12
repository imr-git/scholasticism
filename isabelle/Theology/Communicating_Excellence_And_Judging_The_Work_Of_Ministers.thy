theory Communicating_Excellence_And_Judging_The_Work_Of_Ministers
  imports The_Institutor_The_Minister_And_The_Two_Modes_Of_Christs_Power
begin

lemma the_argument_from_absence_of_envy_requires_every_unexercised_power_of_delegation_to_be_envious:
  fixes excellence :: "'g"
    and couldGive actuallyGave enviousWithholding :: "'g \<Rightarrow> bool"
  assumes "\<not> actuallyGave excellence"
    "\<not> enviousWithholding excellence"
    "\<forall> g. couldGive g \<longrightarrow> \<not> actuallyGave g \<longrightarrow> enviousWithholding g"
  shows "\<not> couldGive excellence"
  using assms by blast

lemma withholding_a_possible_delegation_for_ecclesial_unity_supplies_a_reason_consistent_with_charity:
  fixes grant :: "'g"
    and possible given dividedHope threatensUnity :: "'g \<Rightarrow> bool"
  assumes "possible grant"
    "dividedHope grant"
    "\<forall> g. dividedHope g \<longrightarrow> threatensUnity g"
    "\<forall> g. threatensUnity g \<longrightarrow> \<not> given g"
  shows "(possible grant \<and> \<not> given grant) \<and> \<not> (\<forall> g. possible g \<longrightarrow> given g)"
  using assms by blast

lemma the_comparison_between_justifying_and_creating_needs_a_bridge_from_greater_effect_to_equal_incommunicability:
  fixes justify createWorld :: "'e"
    and greater :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and delegable :: "'e \<Rightarrow> bool"
  assumes "greater justify createWorld"
    "\<not> delegable createWorld"
    "\<forall> x y. greater x y \<longrightarrow> delegable x \<longrightarrow> delegable y"
  shows "\<not> delegable justify"
  using assms by blast

lemma a_created_subordinate_capacity_can_bear_a_relative_title_of_authority_without_becoming_the_divine_power:
  fixes delegated divine :: "'g"
    and created subordinate independent :: "'g \<Rightarrow> bool"
  assumes "created delegated"
    "subordinate delegated"
    "\<not> created divine"
    "\<forall> x. subordinate x \<longrightarrow> \<not> independent x"
  shows "delegated \<noteq> divine \<and> \<not> independent delegated"
  by (rule a_created_ministerial_capacity_to_cleanse_does_not_require_identity_with_the_divine_power[where delegated=delegated and divine=divine and created=created and subordinate=subordinate and independent=independent, OF assms(1-4)])

lemma there_cannot_be_two_independent_principal_heads_under_the_unity_assumed_in_the_objection:
  fixes christ minister :: "'p"
    and principalHead :: "'p \<Rightarrow> bool"
  assumes "principalHead christ"
    "minister \<noteq> christ"
    "\<forall> a b. principalHead a \<longrightarrow> principalHead b \<longrightarrow> a = b"
  shows "\<not> principalHead minister"
  using assms by blast

lemma a_subordinate_head_would_leave_the_one_principal_head_unchanged_in_the_counterfactual:
  fixes christ minister :: "'p"
    and principalHead secondaryHead :: "'p \<Rightarrow> bool"
  assumes "principalHead christ"
    "secondaryHead minister"
    "\<forall> p. secondaryHead p \<longrightarrow> \<not> principalHead p"
  shows "(principalHead christ \<and> secondaryHead minister) \<and> \<not> principalHead minister"
  using assms by blast

lemma johns_learning_that_christ_retained_the_power_distinguishes_a_free_reservation_from_a_known_impossibility:
  fixes power :: "'p"
    and impossibleToDelegate knownReserved :: "'p \<Rightarrow> bool"
  assumes "\<not> knownReserved power"
    "\<forall> p. impossibleToDelegate p \<longrightarrow> knownReserved p"
  shows "\<not> impossibleToDelegate power"
  using assms by blast

lemma lack_of_grace_excludes_giving_grace_from_ones_own_store_under_the_maxim_that_one_gives_what_one_has:
  fixes minister :: "'p"
    and hasGrace givesFromOwn :: "'p \<Rightarrow> bool"
  assumes "\<not> hasGrace minister"
    "\<forall> p. givesFromOwn p \<longrightarrow> hasGrace p"
  shows "\<not> givesFromOwn minister"
  using assms by blast

lemma christ_as_principal_gives_the_same_rite_through_different_personal_ministers:
  fixes first second :: "'a"
    and christ :: "'p"
    and principal minister :: "'a \<Rightarrow> 'p"
    and quality :: "'a \<Rightarrow> 'q"
    and sourceQuality :: "'p \<Rightarrow> 'q"
  assumes "principal first = christ"
    "principal second = christ"
    "minister first \<noteq> minister second"
    "\<forall> a. quality a = sourceQuality (principal a)"
  shows "quality first = quality second \<and> minister first \<noteq> minister second"
  by (rule one_principal_gives_equal_sacramental_quality_through_unequal_ministers[where firstAct=first and secondAct=second and christ=christ and principal=principal and minister=minister and sacramental=quality and sourceQuality=sourceQuality, OF assms(1-4)])

lemma loss_of_charity_would_end_all_ministerial_action_if_vital_union_were_required_for_every_such_action:
  fixes minister :: "'p"
    and charity livingMember actsInstrumentally :: "'p \<Rightarrow> bool"
  assumes "\<not> charity minister"
    "\<forall> p. livingMember p \<longrightarrow> charity p"
    "\<forall> p. actsInstrumentally p \<longrightarrow> livingMember p"
  shows "\<not> actsInstrumentally minister"
  using assms by blast

lemma an_instrument_separate_from_the_artisans_living_body_can_still_be_united_to_the_artisan_in_operation:
  fixes hand tool :: "'e"
    and moved unitedInLife works :: "'e \<Rightarrow> bool"
  assumes "moved hand \<and> unitedInLife hand"
    "moved tool \<and> \<not> unitedInLife tool"
    "\<forall> e. moved e \<longrightarrow> works e"
  shows "(works hand \<and> works tool) \<and> \<not> (\<forall> e. works e \<longrightarrow> unitedInLife e)"
  using assms by blast

lemma treating_ministerial_goodness_as_an_essential_would_make_its_absence_equivalent_to_an_absent_essential_form:
  fixes act :: "'a"
    and administeredByHoly valid :: "'a \<Rightarrow> bool"
  assumes "\<not> administeredByHoly act"
    "\<forall> a. valid a \<longrightarrow> administeredByHoly a"
  shows "\<not> valid act"
  using assms by blast

lemma what_is_fitting_in_the_minister_can_fail_in_a_valid_rite_while_essential_matter_and_form_remain_required:
  fixes act :: "'a"
    and valid properFormAndMatter goodMinister :: "'a \<Rightarrow> bool"
  assumes "valid act"
    "\<forall> a. valid a \<longrightarrow> properFormAndMatter a"
    "\<not> goodMinister act"
  shows "properFormAndMatter act \<and> \<not> (\<forall> a. valid a \<longrightarrow> goodMinister a)"
  using assms by blast

lemma an_unworthy_minister_can_truly_administer_what_christ_retains_as_principal:
  fixes minister :: "'p"
    and executes good valid :: "'p \<Rightarrow> bool"
  assumes "executes minister"
    "\<not> good minister"
    "\<forall> p. executes p \<longrightarrow> valid p"
  shows "valid minister \<and> \<not> good minister"
  by (rule instrumental_efficacy_does_not_require_the_ministers_personal_goodness[where minister=minister and executesRite=executes and goodness=good and valid=valid, OF assms(1-3)])

lemma the_recommendation_of_almsgiving_to_a_sinner_extends_to_sacramental_service_only_if_the_kind_of_service_is_irrelevant:
  fixes alms rite :: "'a"
    and licitForSinner servesGod :: "'a \<Rightarrow> bool"
  assumes "licitForSinner alms"
    "servesGod alms \<and> servesGod rite"
    "\<forall> x y. servesGod x \<longrightarrow> servesGod y \<longrightarrow> licitForSinner x \<longrightarrow> licitForSinner y"
  shows "licitForSinner rite"
  using assms by blast

lemma a_work_can_dispose_an_agent_to_holiness_without_already_being_a_consecrated_ministry:
  fixes alms sacrament :: "'a"
    and disposes alreadyConsecrated requiresPriorHoliness :: "'a \<Rightarrow> bool"
  assumes "disposes alms \<and> \<not> requiresPriorHoliness alms"
    "alreadyConsecrated sacrament"
    "\<forall> a. alreadyConsecrated a \<longrightarrow> requiresPriorHoliness a"
  shows "(disposes alms \<and> requiresPriorHoliness sacrament) \<and> alms \<noteq> sacrament"
  using assms by metis

lemma receiving_any_act_as_consent_to_the_ministers_personal_fault_would_transmit_culpability:
  fixes recipient :: "'p"
    and receives consents culpable :: "'p \<Rightarrow> bool"
  assumes "receives recipient"
    "\<forall> p. receives p \<longrightarrow> consents p"
    "\<forall> p. consents p \<longrightarrow> culpable p"
  shows "culpable recipient"
  using assms by blast

lemma receiving_from_a_minister_presented_by_the_church_distinguishes_reception_from_consent_to_a_private_fault:
  fixes tolerated suspended :: "'c"
    and acceptsAsMinister consentsFault :: "'c \<Rightarrow> bool"
  assumes "acceptsAsMinister tolerated \<and> \<not> consentsFault tolerated"
    "consentsFault suspended"
  shows "(acceptsAsMinister tolerated \<and> tolerated \<noteq> suspended) \<and> \<not> (\<forall> c. acceptsAsMinister c \<longrightarrow> consentsFault c)"
  using assms by metis

lemma a_duty_to_administer_would_produce_the_proposed_dilemma_if_remaining_in_the_same_disposition_were_unavoidable:
  fixes acts omits culpable :: "'a \<Rightarrow> bool"
  assumes "\<forall> a. acts a \<or> omits a"
    "\<forall> a. acts a \<longrightarrow> culpable a"
    "\<forall> a. omits a \<longrightarrow> culpable a"
  shows "\<forall> a. culpable a"
  using assms by blast

lemma repentance_before_administration_supplies_a_course_omitted_by_the_dilemma_of_acting_or_refusing_in_sin:
  fixes repentAndServe :: "'a"
    and fulfillsDuty contrite culpable :: "'a \<Rightarrow> bool"
  assumes "fulfillsDuty repentAndServe \<and> contrite repentAndServe"
    "\<forall> a. fulfillsDuty a \<longrightarrow> contrite a \<longrightarrow> \<not> culpable a"
  shows "(\<exists> a. fulfillsDuty a \<and> \<not> culpable a) \<and> \<not> (\<forall> a. culpable a)"
  using assms by blast

lemma the_validity_of_an_act_can_coexist_with_irreverence_attributed_to_its_minister:
  fixes minister :: "'p"
    and actsUnworthily valid profanes :: "'p \<Rightarrow> bool"
  assumes "actsUnworthily minister"
    "valid minister"
    "\<forall> p. actsUnworthily p \<longrightarrow> profanes p"
  shows "valid minister \<and> profanes minister"
  by (rule a_valid_ministerial_act_can_still_be_gravely_unfitting_for_the_agent[where minister=minister and actsUnworthily=actsUnworthily and validMinistry=valid and profanesSacred=profanes, OF assms(1-3)])

lemma hierarchical_superiority_would_confer_human_sacramental_office_only_if_it_preserved_every_inferior_mode_of_service:
  fixes angel human :: "'p"
    and higher :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and administers :: "'p \<Rightarrow> bool"
  assumes "higher angel human"
    "administers human"
    "\<forall> a b. higher a b \<longrightarrow> administers b \<longrightarrow> administers a"
  shows "administers angel"
  using assms by blast

lemma sharing_the_work_of_illumination_does_not_identify_the_sensible_and_invisible_modes_of_ministry:
  fixes angel human :: "'p"
    and illumines sensibleMode :: "'p \<Rightarrow> bool"
  assumes "illumines angel \<and> \<not> sensibleMode angel"
    "illumines human \<and> sensibleMode human"
  shows "(illumines angel \<and> illumines human) \<and> \<not> (\<forall> p. illumines p \<longrightarrow> sensibleMode p)"
  using assms by blast

lemma transfer_of_sacramental_capacity_from_glorified_humans_to_angels_requires_an_unrestricted_rule_of_likeness:
  fixes saint angel :: "'p"
    and sharesGlory :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and hasCapacity :: "'p \<Rightarrow> bool"
  assumes "sharesGlory saint angel"
    "hasCapacity saint"
    "\<forall> a b. sharesGlory a b \<longrightarrow> hasCapacity a \<longrightarrow> hasCapacity b"
  shows "hasCapacity angel"
  using assms by blast

lemma likeness_in_glory_can_leave_the_natural_condition_relevant_to_human_rites_distinct:
  fixes human angel :: "'p"
    and nature :: "'p \<Rightarrow> 'n"
    and glory :: "'p \<Rightarrow> 'g"
  assumes "glory human = glory angel"
    "nature human \<noteq> nature angel"
  shows "\<not> (\<forall> a b. glory a = glory b \<longrightarrow> nature a = nature b)"
  using assms by blast

lemma a_role_of_an_evil_member_would_transfer_to_its_head_only_if_that_role_derived_from_its_very_membership:
  fixes human head :: "'p"
    and memberOf :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and ministers :: "'p \<Rightarrow> bool"
  assumes "memberOf human head"
    "ministers human"
    "\<forall> x y. memberOf x y \<longrightarrow> ministers x \<longrightarrow> ministers y"
  shows "ministers head"
  using assms by blast

lemma an_evil_human_minister_acts_under_christian_institution_and_acquires_no_ministerial_power_by_malice:
  fixes minister head :: "'p"
    and evil fromOffice ordinarilyMinisters :: "'p \<Rightarrow> bool"
  assumes "evil minister \<and> fromOffice minister"
    "\<forall> p. ordinarilyMinisters p \<longrightarrow> fromOffice p"
    "\<not> fromOffice head"
    "evil head"
  shows "(evil minister \<and> evil head) \<and> \<not> ordinarilyMinisters head"
  using assms by blast

lemma hebrews_fives_description_of_the_human_high_priest_limits_the_ordinary_office_to_its_human_order:
  fixes angel :: "'p"
    and human ordinarilyAppointed :: "'p \<Rightarrow> bool"
  assumes "\<not> human angel"
    "\<forall> p. ordinarilyAppointed p \<longrightarrow> human p"
  shows "\<not> ordinarilyAppointed angel"
  using assms by blast

end
