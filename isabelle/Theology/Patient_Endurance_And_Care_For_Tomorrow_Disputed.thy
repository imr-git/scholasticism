theory Patient_Endurance_And_Care_For_Tomorrow_Disputed
  imports Apparent_Prudence_Ends_And_Truthfulness_Disputed
begin

lemma the_objection_from_first_corinthians_assumes_enduring_the_effect_of_an_injury_is_the_same_as_assenting_to_error:
  fixes praised assentToError :: "'a \<Rightarrow> bool"
    and patientEndurance :: "'a"
  assumes "praised patientEndurance"
    "\<forall> a. assentToError a \<longrightarrow> \<not> praised a"
  shows "\<not> assentToError patientEndurance"
  using assms by blast

lemma acts_classifies_an_improper_retention_under_injustice_but_exclusivity_is_needed_to_exclude_another_moral_description:
  fixes unjust defectInPracticalJudgment :: "'a \<Rightarrow> bool"
    and retention :: "'a"
  assumes "unjust retention"
    "\<forall> a. unjust a \<longrightarrow> \<not> defectInPracticalJudgment a"
  shows "\<not> defectInPracticalJudgment retention"
  using assms by blast

lemma the_objection_from_self_injury_treats_harm_to_the_agent_as_the_intended_object:
  fixes harmsSelf intendsSelfHarm cunning :: "'a \<Rightarrow> bool"
    and wrong :: "'a"
  assumes "harmsSelf wrong"
    "\<forall> a. harmsSelf a \<longrightarrow> intendsSelfHarm a"
    "\<forall> a. cunning a \<longrightarrow> \<not> intendsSelfHarm a"
  shows "\<not> cunning wrong"
  using assms by blast

lemma jobs_question_connects_fraud_with_deception_as_an_intended_end:
  fixes aimsAt :: "'a \<Rightarrow> 'e \<Rightarrow> bool"
    and fraud cunning :: "'a"
    and deception :: "'e"
  assumes "aimsAt fraud deception"
    "aimsAt cunning deception"
  shows "\<exists> e. aimsAt fraud e \<and> aimsAt cunning e"
  using assms by blast

lemma enduring_a_wrong_patiently_can_coexist_with_recognizing_the_truth_about_it:
  fixes enduresPatiently recognizesWrong deceivedInJudgment :: "'p \<Rightarrow> bool"
    and person :: "'p"
  assumes "enduresPatiently person"
    "recognizesWrong person"
    "\<forall> p. recognizesWrong p \<longrightarrow> \<not> deceivedInJudgment p"
  shows "enduresPatiently person \<and> \<not> deceivedInJudgment person"
  using assms by blast

lemma an_unjust_property_act_can_fall_under_avarice_by_its_object_and_under_cunning_by_its_rational_direction:
  fixes unjustAcquisition expressesCunning :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "unjustAcquisition act"
    "expressesCunning act"
  shows "\<not> (\<forall> a. unjustAcquisition a \<longrightarrow> \<not> expressesCunning a)"
  using assms by blast

lemma a_consequence_detrimental_to_the_wrongdoer_can_be_distinguished_from_the_intended_injury_to_another:
  fixes intendsInjury :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and suffersConsequence :: "'p \<Rightarrow> bool"
    and agent neighbor :: "'p"
  assumes "intendsInjury agent neighbor"
    "\<not> intendsInjury agent agent"
    "suffersConsequence agent"
  shows "suffersConsequence agent \<and> neighbor \<noteq> agent"
  using assms by metis

lemma the_psalm_on_stewardship_and_romans_on_diligence_support_due_care_for_what_is_entrusted:
  fixes entrusted caresDue :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and person :: "'p"
    and temporal :: "'g"
  assumes "entrusted person temporal"
    "\<forall> p g. entrusted p g \<longrightarrow> caresDue p g"
  shows "caresDue person temporal"
  using assms by blast

lemma pauls_precept_about_working_for_food_supplies_a_case_of_temporal_concern_ordered_to_sustaining_life:
  fixes earnsBread lawfulCare :: "'a \<Rightarrow> bool"
    and work :: "'a"
  assumes "earnsBread work"
    "\<forall> a. earnsBread a \<longrightarrow> lawfulCare a"
  shows "\<exists> a. earnsBread a \<and> lawfulCare a"
  using assms by blast

lemma attending_to_the_affairs_of_the_poor_can_be_temporal_care_under_the_description_of_a_work_of_mercy:
  fixes temporal merciful praiseworthy :: "'a \<Rightarrow> bool"
    and assistance :: "'a"
  assumes "temporal assistance \<and> merciful assistance"
    "\<forall> a. merciful a \<longrightarrow> praiseworthy a"
  shows "\<exists> a. temporal a \<and> praiseworthy a"
  using assms by blast

lemma matthews_injunction_reaches_anxious_preoccupation_even_where_the_object_is_necessary:
  fixes necessary anxiousCareForbidden :: "'g \<Rightarrow> bool"
    and food :: "'g"
  assumes "necessary food"
    "anxiousCareForbidden food"
  shows "\<not> (\<forall> g. necessary g \<longrightarrow> \<not> anxiousCareForbidden g)"
  using assms by blast

lemma entrusted_temporal_goods_can_be_used_for_need_without_becoming_the_end_of_life:
  fixes entrusted usedForNeed ultimate :: "'g \<Rightarrow> bool"
    and provision :: "'g"
  assumes "entrusted provision"
    "usedForNeed provision"
    "\<forall> g. usedForNeed g \<longrightarrow> \<not> ultimate g"
  shows "entrusted provision \<and> \<not> ultimate provision"
  using assms by blast

lemma the_laborers_moderate_concern_for_bread_fits_the_earlier_example_of_due_temporal_care:
  fixes caresForTemporal displacesSpiritual :: "'a \<Rightarrow> bool"
    and labor :: "'a"
  assumes "caresForTemporal labor"
    "\<not> displacesSpiritual labor"
  shows "\<not> (\<forall> a. caresForTemporal a \<longrightarrow> displacesSpiritual a)"
  using assms by (rule trust_in_providence_is_compatible_with_due_temporal_care)

lemma the_presence_of_a_charitable_end_does_not_by_itself_dispose_of_the_question_of_excess:
  fixes orderedToCharity excessive fittingCare :: "'a \<Rightarrow> bool"
    and assistance :: "'a"
  assumes "orderedToCharity assistance"
    "\<not> excessive assistance"
    "\<forall> a. orderedToCharity a \<longrightarrow> \<not> excessive a \<longrightarrow> fittingCare a"
  shows "fittingCare assistance"
  using assms by blast

lemma the_ant_in_proverbs_provides_an_instance_of_present_preparation_for_a_future_need:
  fixes preparesForFuture commended :: "'a \<Rightarrow> bool"
    and gathering :: "'a"
  assumes "preparesForFuture gathering \<and> commended gathering"
  shows "\<not> (\<forall> a. preparesForFuture a \<longrightarrow> \<not> commended a)"
  using assms by blast

lemma prudential_foresight_has_a_future_object_and_can_therefore_supply_a_case_of_fitting_future_concern:
  fixes prudentialForesight concernsFuture fitting :: "'a \<Rightarrow> bool"
    and act :: "'a"
  assumes "prudentialForesight act"
    "\<forall> a. prudentialForesight a \<longrightarrow> concernsFuture a"
    "\<forall> a. prudentialForesight a \<longrightarrow> fitting a"
  shows "\<exists> a. concernsFuture a \<and> fitting a"
  using assms by blast

lemma the_common_purse_and_the_apostolic_provision_supply_counterexamples_to_an_absolute_ban_on_reserving_goods:
  fixes reservesForLater permissible :: "'a \<Rightarrow> bool"
    and commonPurse :: "'a"
  assumes "reservesForLater commonPurse"
    "permissible commonPurse"
  shows "\<not> (\<forall> a. reservesForLater a \<longrightarrow> \<not> permissible a)"
  using assms by blast

lemma jeromes_gloss_reads_tomorrow_in_matthew_as_a_term_for_the_future:
  fixes anxiousCareProhibited :: "'t \<Rightarrow> bool"
    and tomorrow future :: "'t"
  assumes "anxiousCareProhibited tomorrow"
    "tomorrow = future"
  shows "anxiousCareProhibited future"
  using assms by metis

lemma a_present_preparation_for_later_use_can_take_place_in_its_own_due_season:
  fixes preparationDue delay :: nat
  shows "\<exists>useTime. preparationDue < useTime \<and> useTime = preparationDue + (delay + 1)"
  by auto

lemma the_ordinary_need_of_the_future_leaves_open_whether_the_present_concern_is_premature:
  fixes concern :: "'a \<Rightarrow> bool"
    and fittingAt :: "'a \<Rightarrow> 't \<Rightarrow> bool"
    and futureBusiness :: "'a"
    and today tomorrow :: "'t"
  assumes "concern futureBusiness"
    "fittingAt futureBusiness tomorrow"
    "\<not> fittingAt futureBusiness today"
  shows "concern futureBusiness \<and> today \<noteq> tomorrow"
  using assms by (rule a_real_future_need_may_still_be_attended_to_at_the_wrong_time)

lemma reserving_supplies_for_a_foreseeable_famine_does_not_of_itself_make_temporal_reward_the_purpose_of_divine_service:
  fixes reservesProvision seeksTemporalAsUltimate :: "'a \<Rightarrow> bool"
    and commonStore :: "'a"
  assumes "reservesProvision commonStore"
    "\<not> seeksTemporalAsUltimate commonStore"
  shows "\<not> (\<forall> a. reservesProvision a \<longrightarrow> seeksTemporalAsUltimate a)"
  using assms by blast

lemma the_argument_from_the_disruptive_force_of_desire_assumes_one_cause_for_practical_failure_and_for_a_disordered_use_of_reason:
  fixes impedesPracticalReason sourceOfCounterfeits :: "'v \<Rightarrow> bool"
    and lust :: "'v"
  assumes "impedesPracticalReason lust"
    "\<forall> v. impedesPracticalReason v \<longrightarrow> sourceOfCounterfeits v"
  shows "sourceOfCounterfeits lust"
  using assms by blast

lemma the_objection_from_pride_treats_closeness_to_reason_as_the_decisive_mark_of_a_principal_cause:
  fixes closerToReason greaterSource :: "'v \<Rightarrow> 'v \<Rightarrow> bool"
    and pride greed :: "'v"
  assumes "closerToReason pride greed"
    "\<forall> x y. closerToReason x y \<longrightarrow> greaterSource x y"
  shows "greaterSource pride greed"
  using assms by blast

lemma a_reported_wrong_motivated_by_anger_would_refute_an_exclusively_avaricious_motive_for_every_fault_in_this_group:
  fixes wrongOfThisKind fromAvarice fromAnger :: "'a \<Rightarrow> bool"
    and lapse :: "'a"
  assumes "wrongOfThisKind lapse \<and> fromAnger lapse"
    "\<not> fromAvarice lapse"
  shows "\<exists> a. fromAnger a \<and> wrongOfThisKind a \<and> \<not> fromAvarice a"
  using assms by blast

lemma gregorys_genealogy_lists_fraud_among_the_faults_arising_from_avarice:
  fixes derivativeOfAvarice involvesMisusedReason :: "'v \<Rightarrow> bool"
    and fraud :: "'v"
  assumes "derivativeOfAvarice fraud"
    "involvesMisusedReason fraud"
  shows "\<exists> v. derivativeOfAvarice v \<and> involvesMisusedReason v"
  using assms by blast

lemma an_episode_in_which_deliberative_reason_is_not_exercised_cannot_at_that_time_be_a_disordered_use_of_deliberation:
  fixes absorbed availableAttention deliberates misusesDeliberation :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "absorbed episode"
    "\<forall> a. absorbed a \<longrightarrow> \<not> availableAttention a"
    "\<forall> a. deliberates a \<longrightarrow> availableAttention a"
    "\<forall> a. misusesDeliberation a \<longrightarrow> deliberates a"
  shows "\<not> misusesDeliberation episode"
proof
  assume misuse: "misusesDeliberation episode"
  have block: "\<not> deliberates episode"
    using assms(1,2,3) by (rule capture_by_sensible_pleasure_can_impede_practical_judgment)
  with misuse assms(4) show False by blast
qed

lemma seeking_private_gain_and_seeking_the_appearance_of_excellence_supply_different_formal_descriptions_of_motive:
  fixes seeksUtility seeksDisplay :: "'a \<Rightarrow> bool"
    and greedyCase :: "'a"
  assumes "seeksUtility greedyCase"
    "\<not> seeksDisplay greedyCase"
  shows "\<not> (\<forall> a. seeksUtility a \<longrightarrow> seeksDisplay a)"
  using assms by blast

lemma a_fault_presupposing_deliberation_is_distinguishable_from_the_sudden_impulse_of_anger_described_in_the_reply:
  fixes immediateAnger usesDeliberation deliberativeFault :: "'a \<Rightarrow> bool"
    and episode :: "'a"
  assumes "immediateAnger episode"
    "\<forall> a. immediateAnger a \<longrightarrow> \<not> usesDeliberation a"
    "\<forall> a. deliberativeFault a \<longrightarrow> usesDeliberation a"
  shows "\<not> deliberativeFault episode"
  using assms by blast

end
