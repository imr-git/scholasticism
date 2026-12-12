theory Intention_Faith_And_The_Moral_Object_Of_Ministry
  imports Communicating_Excellence_And_Judging_The_Work_Of_Ministers
begin

lemma an_instrument_that_contributes_no_voluntary_motion_cannot_require_an_independent_intention:
  fixes minister :: "'e"
    and voluntaryMotion needsIntention :: "'e \<Rightarrow> bool"
  assumes "\<not> voluntaryMotion minister"
    "\<forall> x. needsIntention x \<longrightarrow> voluntaryMotion x"
  shows "\<not> needsIntention minister"
  using assms by blast

lemma a_living_instrument_can_be_moved_by_the_principal_and_also_voluntarily_order_its_own_action:
  fixes minister water :: "'e"
    and moved voluntarilySubmits :: "'e \<Rightarrow> bool"
  assumes "moved minister \<and> voluntarilySubmits minister"
    "moved water \<and> \<not> voluntarilySubmits water"
  shows "(moved minister \<and> voluntarilySubmits minister) \<and> \<not> (\<forall> x. moved x \<longrightarrow> voluntarilySubmits x)"
  using assms by blast

lemma the_inaccessibility_of_anothers_private_intention_would_exclude_certainty_if_only_immediate_access_could_justify_recognition:
  fixes recipient :: "'p"
    and knowsMind canRecognize :: "'p \<Rightarrow> bool"
  assumes "\<not> knowsMind recipient"
    "\<forall> p. canRecognize p \<longrightarrow> knowsMind p"
  shows "\<not> canRecognize recipient"
  using assms by blast

lemma an_outward_ecclesial_profession_can_support_recognition_without_claiming_access_to_the_ministers_unexpressed_mind:
  fixes ordinary contrary :: "'c"
    and churchWords outwardContrary recognized :: "'c \<Rightarrow> bool"
  assumes "churchWords ordinary \<and> \<not> outwardContrary ordinary"
    "churchWords contrary \<and> outwardContrary contrary"
    "\<forall> c. churchWords c \<longrightarrow> \<not> outwardContrary c \<longrightarrow> recognized c"
    "\<forall> c. outwardContrary c \<longrightarrow> \<not> recognized c"
  shows "recognized ordinary \<and> \<not> (\<forall> c. churchWords c \<longrightarrow> recognized c)"
  using assms by blast

lemma momentary_distraction_would_erase_intention_if_only_a_current_act_of_attention_counted:
  fixes interval :: "'c"
    and presentlyAttentive intends :: "'c \<Rightarrow> bool"
  assumes "\<not> presentlyAttentive interval"
    "\<forall> c. intends c \<longrightarrow> presentlyAttentive c"
  shows "\<not> intends interval"
  using assms by blast

lemma a_prior_intention_continuing_to_govern_an_act_can_survive_an_interval_of_involuntary_distraction:
  fixes act :: "'c"
    and initiallyIntended continues presentlyAttentive valid :: "'c \<Rightarrow> bool"
  assumes "initiallyIntended act"
    "continues act"
    "\<not> presentlyAttentive act"
    "\<forall> c. initiallyIntended c \<longrightarrow> continues c \<longrightarrow> valid c"
  shows "valid act \<and> \<not> (\<forall> c. valid c \<longrightarrow> presentlyAttentive c)"
  using assms by blast

lemma the_deliberate_character_of_the_rite_excludes_treating_its_sacramental_determination_as_a_coincidence:
  fixes rite :: "'c"
    and intended accidental :: "'c \<Rightarrow> bool"
  assumes "\<not> accidental rite"
    "\<forall> c. \<not> intended c \<longrightarrow> accidental c"
  shows "intended rite"
  using assms by blast

lemma faith_directing_intention_does_not_make_personal_orthodoxy_necessary_without_a_converse_about_every_relevant_intention:
  fixes minister :: "'p"
    and valid intends believes :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. valid p \<longrightarrow> intends p"
    "\<forall> p. intends p \<longrightarrow> believes p"
    "\<not> believes minister"
  shows "\<not> valid minister"
  using assms by blast

lemma a_ministers_error_and_a_real_intention_to_enact_the_churchs_rite_can_coexist:
  fixes empty sincere :: "'a"
    and fullExterior mistaken intends valid mayRepeat :: "'a \<Rightarrow> bool"
  assumes "fullExterior empty \<and> fullExterior sincere"
    "mistaken empty \<and> mistaken sincere"
    "\<not> intends empty \<and> intends sincere"
    "\<forall> a. valid a \<longrightarrow> intends a"
    "\<forall> a. fullExterior a \<longrightarrow> intends a \<longrightarrow> valid a"
    "\<forall> a. valid a \<longrightarrow> \<not> mayRepeat a"
  shows "(mistaken sincere \<and> valid sincere \<and> \<not> mayRepeat sincere) \<and> (fullExterior empty \<and> \<not> valid empty) \<and> \<not> (\<forall> a. mistaken a \<longrightarrow> mayRepeat a)"
  by (rule the_distinction_between_faith_and_baptismal_intention_preserves_the_validity_of_an_erring_ministers_solemn_act[where empty=empty and sincere=sincere and fullExterior=fullExterior and mistaken=mistaken and intendsBaptism=intends and valid=valid and mayRepeat=mayRepeat, OF assms(1-6)])

lemma leos_report_of_interrupted_rites_at_alexandria_is_consistent_with_different_accounts_of_ministerial_power:
  fixes alexandria :: "'p"
    and offering chrism :: "'p \<Rightarrow> bool"
  assumes "\<not> offering alexandria \<and> \<not> chrism alexandria"
  shows "(\<exists> authorized. (\<forall> p. offering p \<or> chrism p \<longrightarrow> authorized p) \<and> authorized alexandria) \<and> (\<exists> authorized. (\<forall> p. offering p \<or> chrism p \<longrightarrow> authorized p) \<and> \<not> authorized alexandria)"
  by (rule the_interruption_of_public_rites_at_alexandria_alone_does_not_decide_ministerial_power[where alexandria=alexandria and offering=offering and chrism=chrism, OF assms(1)])

lemma a_form_preserved_in_a_rite_can_coexist_with_the_recipient_lacking_its_saving_fruit:
  fixes rite :: "'r"
    and recipient :: "'p"
    and keepsForm valid :: "'r \<Rightarrow> bool"
    and unworthy receivesFruit :: "'r \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "keepsForm rite"
    "\<forall> r. keepsForm r \<longrightarrow> valid r"
    "unworthy rite recipient"
    "\<forall> r p. unworthy r p \<longrightarrow> \<not> receivesFruit r p"
  shows "valid rite \<and> \<not> receivesFruit rite recipient \<and> \<not> (\<forall> r p. valid r \<longrightarrow> receivesFruit r p)"
  by (rule the_same_rite_can_be_valid_in_itself_and_barren_for_a_particular_recipient[where rite=rite and recipient=recipient and keepsForm=keepsForm and valid=valid and receivesUnworthily=unworthy and receivesPromisedEffect=receivesFruit, OF assms(1-4)])

lemma the_prohibition_of_communion_would_remove_capacity_to_confer_only_if_permission_were_necessary_for_capacity:
  fixes separated :: "'p"
    and permitted hasCapacity :: "'p \<Rightarrow> bool"
  assumes "\<not> permitted separated"
    "\<forall> p. hasCapacity p \<longrightarrow> permitted p"
  shows "\<not> hasCapacity separated"
  using assms by blast

lemma suspension_can_remove_permission_for_an_act_while_the_sacramental_character_retains_its_capacity:
  fixes minister :: "'p"
    and character permitted confers culpable :: "'p \<Rightarrow> bool"
  assumes "character minister"
    "\<not> permitted minister"
    "\<forall> p. character p \<longrightarrow> confers p"
    "\<forall> p. confers p \<longrightarrow> \<not> permitted p \<longrightarrow> culpable p"
  shows "(confers minister \<and> culpable minister) \<and> \<not> (\<forall> p. character p \<longrightarrow> permitted p)"
  using assms by blast

lemma augustines_unchanged_sacrament_can_be_present_in_two_subjects_with_different_conduct:
  fixes one other :: "'p"
    and receives walksWell :: "'p \<Rightarrow> bool"
  assumes "receives one \<and> walksWell one"
    "receives other \<and> \<not> walksWell other"
  shows "(receives one \<and> receives other) \<and> \<not> (\<forall> p. receives p \<longrightarrow> walksWell p)"
  using assms by blast

lemma conformity_to_the_churchs_intention_concerning_the_rite_implies_rectitude_of_every_end_only_with_a_transfer_rule:
  fixes minister :: "'p"
    and intendsRite intendsGoodUse valid :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. valid p \<longrightarrow> intendsRite p"
    "\<forall> p. intendsRite p \<longrightarrow> intendsGoodUse p"
    "\<not> intendsGoodUse minister"
  shows "\<not> valid minister"
  using assms by blast

lemma a_rite_truly_intended_by_the_minister_can_be_valid_even_when_the_ministers_further_end_is_culpable:
  fixes minister :: "'p"
    and intendsRite evilEnd valid culpable :: "'p \<Rightarrow> bool"
  assumes "intendsRite minister"
    "evilEnd minister"
    "\<forall> p. intendsRite p \<longrightarrow> valid p"
    "\<forall> p. evilEnd p \<longrightarrow> culpable p"
  shows "valid minister \<and> culpable minister"
  by (rule an_evil_further_purpose_can_follow_a_valid_sacramental_intention[where minister=minister and intendsChurchRite=intendsRite and furtherEvilPurpose=evilEnd and valid=valid and culpable=culpable, OF assms(1-4)])

lemma the_a_fortiori_from_a_playful_pretense_to_an_evil_ulterior_aim_requires_moral_gravity_to_order_invalidation:
  fixes pretense evilAim :: "'a"
    and worse :: "'a \<Rightarrow> 'a \<Rightarrow> bool"
    and valid :: "'a \<Rightarrow> bool"
  assumes "worse evilAim pretense"
    "\<not> valid pretense"
    "\<forall> a b. worse a b \<longrightarrow> valid a \<longrightarrow> valid b"
  shows "\<not> valid evilAim"
  using assms by blast

lemma play_that_excludes_the_intended_rite_differs_from_an_ulterior_end_after_a_genuinely_intended_rite:
  fixes theatrical :: "'a"
    and immerses formula intends approved affirmed denied :: "'a \<Rightarrow> bool"
  assumes "immerses theatrical"
    "formula theatrical"
    "\<not> intends theatrical"
    "\<forall> a. approved a \<longrightarrow> intends a"
    "\<not> affirmed theatrical \<and> \<not> denied theatrical"
  shows "(\<not> affirmed theatrical \<and> \<not> denied theatrical) \<and> \<not> approved theatrical \<and> \<not> (\<forall> a. immerses a \<longrightarrow> formula a \<longrightarrow> approved a)"
  by (rule augustines_suspension_of_judgment_about_an_entirely_playful_act_is_distinct_from_the_schools_negative_determination[where theatrical=theatrical and immerses=immerses and formula=formula and intendsBaptism=intends and approvedBySchool=approved and affirmedByAugustine=affirmed and deniedByAugustine=denied, OF assms(1-5)])

lemma the_objection_from_the_darkened_eye_requires_the_fault_of_the_agent_to_taint_the_sacrament_itself:
  fixes act :: "'c"
    and rite evilAim corrupted :: "'c \<Rightarrow> bool"
  assumes "evilAim act"
    "\<forall> a. evilAim a \<longrightarrow> corrupted a"
    "\<forall> a. rite a \<longrightarrow> \<not> corrupted a"
  shows "\<not> rite act"
  using assms by blast

lemma a_messengers_bad_intention_need_not_alter_the_givers_intention_or_the_actual_delivery_of_alms:
  fixes giver messenger :: "'p"
    and alms :: "'a"
    and carries :: "'p \<Rightarrow> 'a \<Rightarrow> bool"
    and rightEnd badEnd :: "'p \<Rightarrow> bool"
  assumes "carries messenger alms"
    "rightEnd giver"
    "badEnd messenger"
    "\<forall> p. badEnd p \<longrightarrow> \<not> rightEnd p"
  shows "(carries messenger alms \<and> rightEnd giver) \<and> messenger \<noteq> giver"
  using assms by metis

lemma a_fault_counted_as_personal_malice_would_leave_validity_intact_under_the_earlier_result:
  fixes minister :: "'p"
    and personalMalice intendsRite valid :: "'p \<Rightarrow> bool"
  assumes "personalMalice minister"
    "intendsRite minister"
    "\<forall> p. intendsRite p \<longrightarrow> valid p"
  shows "valid minister \<and> personalMalice minister"
  using assms by blast

end
