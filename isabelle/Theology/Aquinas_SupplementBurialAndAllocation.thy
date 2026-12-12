theory Aquinas_SupplementBurialAndAllocation
  imports Aquinas_SupplementLiturgicalAndCommonGoods
begin

lemma a_meritorious_offering_at_a_tomb_does_not_locate_its_efficacy_in_the_burial_site_itself:
  fixes offering :: "'e"
    and accepted intrinsicallyEffectiveSite :: "'e \<Rightarrow> bool"
  assumes "accepted offering \<and> \<not> intrinsicallyEffectiveSite offering"
  shows "\<not> ((\<forall> p. accepted p \<longrightarrow> intrinsicallyEffectiveSite p))"
  using assms by blast

lemma burial_instructions_can_convey_a_belief_about_resurrection_without_presupposing_sensation_in_the_dead_body:
  fixes arrangement :: "'e"
    and affirmsResurrection presupposesSensation :: "'e \<Rightarrow> bool"
  assumes "affirmsResurrection arrangement \<and> \<not> presupposesSensation arrangement"
  shows "\<not> ((\<forall> w. affirmsResurrection w \<longrightarrow> presupposesSensation w))"
  using assms by blast

lemma the_almsgiving_argument_can_establish_a_service_to_the_dead_without_deriving_eternal_reward_from_interment:
  fixes burial :: "'e"
    and workOfMercy servesPerson :: "'e \<Rightarrow> bool"
  assumes "workOfMercy burial"
      "(\<forall> w. workOfMercy w \<longrightarrow> servesPerson w)"
  shows "servesPerson burial"
  using assms by blast

lemma a_faithful_request_for_sacred_burial_may_be_fulfilled_through_intercession_without_a_necessary_effect_of_location:
  fixes request :: "'e"
    and seeksIntercession grantsBySiteAlone :: "'e \<Rightarrow> bool"
  assumes "seeksIntercession request \<and> \<not> grantsBySiteAlone request"
  shows "\<not> ((\<forall> w. seeksIntercession w \<longrightarrow> grantsBySiteAlone w))"
  using assms by blast

lemma a_harm_arising_from_vain_intention_does_not_show_the_location_itself_to_be_an_intrinsic_cause_of_harm:
  fixes burial :: "'e"
    and fromVainIntention fromSiteAlone :: "'e \<Rightarrow> bool"
  assumes "fromVainIntention burial \<and> \<not> fromSiteAlone burial"
  shows "\<not> ((\<forall> w. fromVainIntention w \<longrightarrow> fromSiteAlone w))"
  using assms by blast

lemma a_duty_of_humanity_can_be_fulfilled_without_serving_as_a_guarantee_of_eternal_life:
  fixes funeral :: "'e"
    and humaneDuty eternalGuarantee :: "'e \<Rightarrow> bool"
  assumes "humaneDuty funeral \<and> \<not> eternalGuarantee funeral"
  shows "\<not> ((\<forall> w. humaneDuty w \<longrightarrow> eternalGuarantee w))"
  using assms by blast

lemma the_living_can_receive_consolation_from_funeral_pomp_without_its_directly_helping_the_departed:
  fixes display :: "'e"
    and consolesLiving directAidToDeparted :: "'e \<Rightarrow> bool"
  assumes "consolesLiving display \<and> \<not> directAidToDeparted display"
  shows "\<not> ((\<forall> w. consolesLiving w \<longrightarrow> directAidToDeparted w))"
  using assms by blast

lemma deprivation_of_burial_by_persecutors_cannot_imperil_eternal_life_on_the_scriptural_limit_to_their_power:
  fixes persecution :: "'e"
    and canDepriveOfBurial canImperilEternalLife :: "'e \<Rightarrow> bool"
  assumes "canDepriveOfBurial persecution"
      "\<not> canImperilEternalLife persecution"
  shows "\<not> ((\<forall> w. canDepriveOfBurial w \<longrightarrow> canImperilEternalLife w))"
  using assms by blast

lemma a_memorial_can_help_the_departed_through_remembrance_and_prayer_without_making_burial_a_condition_of_rest:
  fixes memorial person :: "'e"
    and promptsRemembrance givesRestBySite :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and remembered promptedPrayer :: "'e \<Rightarrow> bool"
  assumes "promptsRemembrance memorial person"
      "(\<forall> m p. promptsRemembrance m p \<longrightarrow> remembered p)"
      "(\<forall> p. remembered p \<longrightarrow> promptedPrayer p)"
      "\<not> givesRestBySite memorial person"
  shows "promptedPrayer person \<and> \<not> givesRestBySite memorial person"
  using assms by blast

lemma offering_wax_or_oil_can_be_understood_as_worship_or_as_a_gift_to_church_or_poor:
  fixes gift :: "'e"
    and churchUse poorRelief worship countsAsService :: "'e \<Rightarrow> bool"
  assumes "churchUse gift \<or> poorRelief gift \<or> worship gift"
      "churchUse gift \<longrightarrow> countsAsService gift"
      "poorRelief gift \<longrightarrow> countsAsService gift"
      "worship gift \<longrightarrow> countsAsService gift"
  shows "countsAsService gift"
  using assms by blast

lemma recognition_of_divine_providence_over_the_body_is_compatible_with_denying_sensation_to_a_dead_body:
  fixes deceasedBody :: "'e"
    and underProvidence presentlyFeels :: "'e \<Rightarrow> bool"
  assumes "underProvidence deceasedBody \<and> \<not> presentlyFeels deceasedBody"
  shows "\<not> ((\<forall> b. underProvidence b \<longrightarrow> presentlyFeels b))"
  using assms by blast

lemma a_persons_earlier_concern_for_the_body_can_ground_a_service_it_is_no_longer_in_their_power_to_perform:
  fixes person burial :: "'e"
    and desiredDuringLife canNowPerform othersFulfill :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "desiredDuringLife person burial"
      "\<not> canNowPerform person burial"
      "othersFulfill person burial"
  shows "desiredDuringLife person burial \<and> \<not> canNowPerform person burial \<and> othersFulfill person burial"
  using assms by blast

lemma an_intention_to_commend_a_person_to_a_saint_can_be_realized_without_an_automatic_benefit_from_the_site:
  fixes burial :: "'e"
    and commendsToSaint automaticAtSite :: "'e \<Rightarrow> bool"
  assumes "commendsToSaint burial \<and> \<not> automaticAtSite burial"
  shows "commendsToSaint burial \<and> \<not> (commendsToSaint burial \<longrightarrow> automaticAtSite burial)"
  using assms by blast

lemma the_article_restricts_the_alleged_harm_of_sacred_burial_to_the_decedents_vain_arrangement:
  fixes person :: "'e"
    and vainlySought harmedByChoice :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. harmedByChoice p \<longrightarrow> vainlySought p)"
      "\<not> vainlySought person"
  shows "\<not> harmedByChoice person"
  using assms by blast

lemma public_illumination_does_not_model_a_payment_assigned_to_one_named_debtor:
  fixes named bystander :: "'e"
    and illuminated credited :: "'e \<Rightarrow> bool"
  assumes "illuminated named \<and> illuminated bystander"
      "credited named \<and> \<not> credited bystander"
  shows "\<not> ((\<forall> x. illuminated x \<longrightarrow> credited x)) \<and> named \<noteq> bystander"
  using assms by auto

lemma a_recipients_greater_capacity_for_a_gift_does_not_by_itself_establish_actual_designation_of_that_gift:
  fixes worthy :: "'e"
    and eligible explicitlyNamed :: "'e \<Rightarrow> bool"
  assumes "eligible worthy \<and> \<not> explicitlyNamed worthy"
  shows "\<not> ((\<forall> p. eligible p \<longrightarrow> explicitlyNamed p))"
  using assms by blast

lemma different_access_to_means_of_relief_does_not_determine_the_order_of_the_final_goods_compared_in_the_beatitude:
  fixes temporalPoor temporalRich finalPoor finalRich :: "nat"
  assumes "temporalPoor < temporalRich"
      "finalRich < finalPoor"
  shows "temporalPoor < temporalRich \<and> \<not> finalPoor \<le> finalRich"
  using assms by arith

lemma a_debt_payment_to_a_named_account_can_leave_a_bystanders_separate_debt_undischarged:
  fixes named bystander :: "'e"
    and credited :: "'e \<Rightarrow> bool"
  assumes "credited named \<and> \<not> credited bystander"
  shows "named \<noteq> bystander"
  using assms by auto

lemma on_the_transferred_satisfaction_rule_the_designation_condition_survives_extension_from_the_living_to_the_dead:
  fixes work dead :: "'e"
    and credited named :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> w p. credited w p \<longrightarrow> named w p)"
      "\<not> named work dead"
  shows "\<not> credited work dead"
  using assms by blast

definition payment_by_designation :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> nat" where
 "payment_by_designation amount beneficiary reader = (if beneficiary = reader then amount else 0)"
lemma a_fixed_payment_to_a_named_person_is_exclusive_even_when_charity_allows_a_bystander_to_share_consolation:
 assumes "named \<noteq> other" "consolation named \<and> consolation other"
 shows "payment_by_designation amount named named = amount \<and> payment_by_designation amount named other = 0 \<and> consolation other"
 using assms by (simp add: payment_by_designation_def)

lemma common_light_and_exclusive_payment_can_both_be_true_of_the_same_situation_under_different_descriptions:
  fixes amount named other :: "nat"
  assumes "named \<noteq> other"
      "0 < amount"
  shows "payment_by_designation amount named named \<noteq> payment_by_designation amount named other"
  using assms by (simp add: payment_by_designation_def)

lemma a_conditional_qualification_to_receive_does_not_force_an_offering_to_be_made:
  fixes person :: "'e"
    and eligible receivedOffering :: "'e \<Rightarrow> bool"
  assumes "eligible person"
      "\<not> receivedOffering person"
  shows "\<not> ((\<forall> p. eligible p \<longrightarrow> receivedOffering p))"
  using assms by blast

lemma priority_in_one_temporary_respect_is_compatible_with_a_different_order_in_relation_to_the_kingdom:
  fixes reliefRich reliefPoor kingdomRich kingdomPoor :: "nat"
  assumes "reliefPoor < reliefRich \<and> kingdomRich < kingdomPoor"
  shows "\<not> (reliefPoor < reliefRich \<longrightarrow> kingdomPoor < kingdomRich)"
  using assms by arith

end
