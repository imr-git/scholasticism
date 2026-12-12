theory The_Creditor_The_Giver_Of_The_Price_And_The_Instrument
  imports How_Merit_Satisfaction_And_Sacrifice_Are_Predicated
begin

lemma if_redemption_required_losing_all_divine_ownership_the_psalms_claim_of_continued_ownership_would_exclude_it:
  fixes person :: "'p"
    and alwaysGoverned redeemed :: "'p \<Rightarrow> bool"
  assumes "alwaysGoverned person"
    "\<forall> p. redeemed p \<longrightarrow> \<not> alwaysGoverned p"
  shows "\<not> redeemed person"
  using assms by blast

lemma continuing_divine_governance_and_a_lost_union_of_charity_are_compatible_in_the_same_person:
  fixes human captor :: "'p"
    and lives governed captive inCharity :: "'p \<Rightarrow> bool"
  assumes "lives human"
    "lives captor"
    "\<forall> p. lives p \<longrightarrow> governed p"
    "captive human"
    "\<not> inCharity human"
  shows "(governed human \<and> governed captor) \<and> \<not> (\<forall> p. governed p \<longrightarrow> inCharity p)"
proof -
  have master: "(governed human \<and> governed captor) \<and> \<not> (\<forall> p. captive p \<longrightarrow> \<not> governed p)" by (rule the_captive_and_captor_depend_on_one_giver_of_life_even_during_the_permitted_captivity[where human=human and captor=captor and alive=lives and underGovernance=governed and underCaptor=captive, OF assms(1-4)])
  with assms(5) show ?thesis by blast
qed

lemma fraudulent_acquisition_cannot_supply_the_title_needed_for_a_payment_owed_to_a_captor:
  fixes captor :: "'p"
    and usurps hasTitle owedPrice :: "'p \<Rightarrow> bool"
  assumes "usurps captor"
    "\<forall> p. usurps p \<longrightarrow> \<not> hasTitle p"
    "\<forall> p. owedPrice p \<longrightarrow> hasTitle p"
  shows "\<not> hasTitle captor \<and> \<not> owedPrice captor"
  using assms by blast

lemma permission_of_the_captivity_can_require_a_reckoning_to_the_judge_without_conceding_a_title_to_the_captor:
  fixes c :: "'c"
    and deserved permitted wrongs title owedCaptor owedJudge :: "'c \<Rightarrow> bool"
  assumes "deserved c"
    "\<forall> x. deserved x \<longrightarrow> permitted x"
    "wrongs c"
    "\<forall> x. title x \<longrightarrow> \<not> wrongs x"
    "\<forall> x. owedCaptor x \<longrightarrow> title x"
    "\<forall> x. deserved x \<longrightarrow> owedJudge x"
  shows "owedJudge c \<and> permitted c \<and> \<not> owedCaptor c"
proof -
  have earlier: "permitted c \<and> \<not> title c \<and> \<not> owedCaptor c" by (rule divine_permission_and_the_absence_of_a_captors_title_allow_satisfaction_without_payment_owed_to_the_captor[where captivity=c and deserved=deserved and permitted=permitted and wrongsCaptive=wrongs and justTitle=title and owedToCaptor=owedCaptor, OF assms(1-5)])
  with assms(1,6) show ?thesis by blast
qed

lemma the_claim_that_every_price_goes_to_the_holder_would_make_payment_to_the_captor_necessary:
  fixes captive captor :: "'p"
    and heldBy paysTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and redeemed :: "'p \<Rightarrow> bool"
  assumes "heldBy captive captor"
    "\<not> paysTo captive captor"
    "\<forall> a b. heldBy a b \<longrightarrow> redeemed a \<longrightarrow> paysTo a b"
  shows "\<not> redeemed captive"
  using assms by blast

lemma paying_the_creditor_and_being_held_by_another_distinguish_recipient_from_captor:
  fixes god captor :: "'p"
    and receivesPrice creditor holds :: "'p \<Rightarrow> bool"
  assumes "creditor god"
    "receivesPrice god"
    "holds captor"
    "\<forall> p. receivesPrice p \<longrightarrow> creditor p"
    "\<not> creditor captor"
  shows "(creditor god \<and> receivesPrice god) \<and> (holds captor \<and> \<not> receivesPrice captor)"
  using assms by blast

lemma first_peter_and_galatians_locate_the_price_in_the_passion_without_requiring_a_monetary_medium:
  fixes offering :: "'g"
    and dischargesDebt price monetary :: "'g \<Rightarrow> bool"
  assumes "\<not> monetary offering"
    "dischargesDebt offering"
    "\<forall> g. dischargesDebt g \<longrightarrow> price g"
  shows "(price offering \<and> \<not> monetary offering) \<and> \<not> (\<forall> g. price g \<longrightarrow> monetary g)"
  using assms by blast

lemma a_common_divine_title_can_support_redemption_ascribed_to_the_trinity_under_that_description:
  fixes father son :: "'p"
    and calledGodOfTruth redeemsPrincipally :: "'p \<Rightarrow> bool"
  assumes "calledGodOfTruth father \<and> calledGodOfTruth son"
    "\<forall> p. calledGodOfTruth p \<longrightarrow> redeemsPrincipally p"
  shows "redeemsPrincipally father \<and> redeemsPrincipally son"
  using assms by blast

lemma the_gloss_on_the_god_of_truth_joins_the_one_addressed_with_the_one_in_whose_voice_the_prayer_is_heard:
  fixes father christ :: "'p"
    and event :: "'e"
    and principal immediate :: "'p \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "principal father event"
    "immediate christ event"
    "father \<noteq> christ"
  shows "(\<exists> e. principal father e \<and> immediate christ e) \<and> \<not> (\<forall> p q e. principal p e \<longrightarrow> immediate q e \<longrightarrow> p = q)"
  using assms by blast

lemma calling_the_one_who_gives_the_son_a_giver_of_the_price_does_not_specify_the_mode_of_giving:
  fixes father :: "'p"
    and gift :: "'g"
    and furnishes :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and isPrice :: "'g \<Rightarrow> bool"
  assumes "furnishes father gift"
    "isPrice gift"
  shows "\<exists> g. furnishes father g \<and> isPrice g"
  using assms by blast

lemma the_mandate_of_the_father_can_be_the_source_of_the_payment_made_immediately_by_christ:
  fixes christ father price :: "'e"
    and gives empowers :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "gives christ price"
    "empowers father christ"
    "christ \<noteq> father"
  shows "(\<exists> p. empowers father p \<and> gives p price) \<and> christ \<noteq> father"
proof -
  have payer: "\<exists> p. empowers father p \<and> gives p price" by (rule the_immediate_giver_of_the_price_is_distinct_from_the_principal_source[where christ=christ and father=father and price=price and givesAsPrice=gives and empowers=empowers, OF assms(1,2)])
  with assms(3) show ?thesis by blast
qed

lemma pauls_suffering_for_the_church_would_count_as_redemptive_only_if_every_beneficial_suffering_did:
  fixes paul :: "'e"
    and benefits redeems :: "'e \<Rightarrow> bool"
  assumes "benefits paul"
    "\<forall> e. benefits e \<longrightarrow> redeems e"
  shows "redeems paul"
  using assms by blast

lemma pauls_exhortation_can_benefit_the_church_without_having_the_redeeming_efficacy_of_christs_act:
  fixes paul christ :: "'e"
    and benefits redeems :: "'e \<Rightarrow> bool"
  assumes "benefits paul"
    "paul \<noteq> christ"
    "\<forall> e. redeems e \<longrightarrow> e = christ"
  shows "(benefits paul \<and> \<not> redeems paul) \<and> \<not> (\<forall> e. benefits e \<longrightarrow> redeems e)"
proof -
  have master: "benefits paul \<and> \<not> redeems paul" by (rule a_martyrs_suffering_can_benefit_others_without_redeeming_them[where paul=paul and christ=christ and benefits=benefits and redeems=redeems, OF assms(1-3)])
  then show ?thesis by blast
qed

lemma the_uniqueness_of_the_one_who_bore_the_curse_is_relevant_to_the_immediate_title_in_galatians:
  fixes christ :: "'p"
    and bearsCurse redeemsThus :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. redeemsThus p \<longrightarrow> bearsCurse p"
    "\<forall> p. bearsCurse p \<longrightarrow> p = christ"
  shows "\<forall> p. redeemsThus p \<longrightarrow> p = christ"
  using assms by blast

lemma taking_weakness_in_the_assumed_flesh_as_absence_of_all_power_would_block_an_efficient_role:
  fixes passion :: "'e"
    and weak powerful efficacious :: "'e \<Rightarrow> bool"
  assumes "weak passion"
    "\<forall> e. weak e \<longrightarrow> \<not> powerful e"
    "\<forall> e. efficacious e \<longrightarrow> powerful e"
  shows "\<not> efficacious passion"
  using assms by blast

lemma power_derived_from_the_principal_can_belong_to_a_weak_human_instrument:
  fixes humanAct divinePower salvation :: "'e"
    and instrumentOf produces :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and weak :: "'e \<Rightarrow> bool"
  assumes "instrumentOf humanAct divinePower"
    "produces divinePower salvation"
    "\<forall> x y z. instrumentOf x y \<longrightarrow> produces y z \<longrightarrow> produces x z"
    "weak humanAct"
  shows "(produces humanAct salvation \<and> produces divinePower salvation) \<and> weak humanAct"
proof -
  have both: "produces humanAct salvation \<and> produces divinePower salvation" by (rule instrumental_human_action_does_not_displace_the_principal_divine_cause[where humanAct=humanAct and divinePower=divinePower and miracle=salvation and instrumentOf=instrumentOf and produces=produces, OF assms(1-3)])
  with assms(4) show ?thesis by blast
qed

lemma requiring_spatial_contact_for_every_recipient_would_exclude_the_distant_recipient:
  fixes distant :: "'p"
    and spatialContact reached :: "'p \<Rightarrow> bool"
  assumes "\<not> spatialContact distant"
    "\<forall> p. reached p \<longrightarrow> spatialContact p"
  shows "\<not> reached distant"
  using assms by blast

lemma faith_and_the_sacraments_are_the_contact_named_for_receiving_a_spiritual_effect_at_a_distance:
  fixes distant :: "'p"
    and throughFaith spiritualContact spatialContact receives :: "'p \<Rightarrow> bool"
  assumes "throughFaith distant"
    "\<forall> p. throughFaith p \<longrightarrow> spiritualContact p"
    "\<forall> p. spiritualContact p \<longrightarrow> receives p"
    "\<not> spatialContact distant"
  shows "(spiritualContact distant \<and> receives distant) \<and> \<not> (\<forall> p. receives p \<longrightarrow> spatialContact p)"
  using assms by blast

lemma receiving_a_reward_from_another_would_exclude_efficiency_only_if_one_respect_exhausted_the_causal_account:
  fixes passion :: "'e"
    and merits effects :: "'e \<Rightarrow> bool"
  assumes "merits passion"
    "\<forall> e. merits e \<longrightarrow> \<not> effects e"
  shows "\<not> effects passion"
  using assms by blast

lemma a_single_event_can_be_meritorious_by_the_will_and_efficient_by_its_divine_source_under_different_respects:
  fixes passion :: "'e"
    and will divineSource :: "'r"
    and meritsUnder effectsUnder :: "'e \<Rightarrow> 'r \<Rightarrow> bool"
  assumes "meritsUnder passion will"
    "effectsUnder passion divineSource"
    "will \<noteq> divineSource"
  shows "(\<exists> e r s. meritsUnder e r \<and> effectsUnder e s \<and> r \<noteq> s) \<and> \<not> (\<forall> e r s. meritsUnder e r \<longrightarrow> \<not> effectsUnder e s)"
  using assms by blast

lemma pauls_word_of_the_cross_as_divine_power_supplies_an_efficient_cause_under_the_teaching_about_divine_power:
  fixes cross :: "'e"
    and exercisesDivinePower effectiveForSalvation :: "'e \<Rightarrow> bool"
  assumes "exercisesDivinePower cross"
    "\<forall> e. exercisesDivinePower e \<longrightarrow> effectiveForSalvation e"
  shows "effectiveForSalvation cross"
  using assms by blast

end
