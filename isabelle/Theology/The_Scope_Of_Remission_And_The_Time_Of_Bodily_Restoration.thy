theory The_Scope_Of_Remission_And_The_Time_Of_Bodily_Restoration
  imports Consent_Parental_Care_And_The_Limits_Of_Human_Ministry
begin

lemma an_exact_reversal_of_what_is_transmitted_by_birth_would_extend_only_to_inherited_fault:
  fixes chosen :: "'f"
    and inherited removed :: "'f \<Rightarrow> bool"
  assumes "\<not> inherited chosen"
    "\<forall> f. removed f \<longrightarrow> inherited f"
  shows "\<not> removed chosen"
  using assms by blast

lemma pauls_asymmetry_between_adam_and_christ_includes_a_voluntary_fault_never_transmitted_at_bodily_birth:
  fixes original voluntary :: "'f"
    and inherited former remitted :: "'f \<Rightarrow> bool"
  assumes "inherited original \<and> \<not> inherited voluntary"
    "former original \<and> former voluntary"
    "\<forall> f. former f \<longrightarrow> remitted f"
  shows "(remitted original \<and> remitted voluntary) \<and> \<not> (\<forall> f. remitted f \<longrightarrow> inherited f)"
  using assms by blast

lemma the_exclusion_of_a_later_sacramental_benefit_from_prior_repentance_requires_an_exhaustive_account_of_the_benefit:
  fixes prior now :: "'t"
    and pardoned largerBenefit :: "'t \<Rightarrow> bool"
  assumes "pardoned prior"
    "\<forall> t. pardoned t \<longrightarrow> \<not> largerBenefit now"
  shows "\<not> largerBenefit now"
  using assms by blast

lemma the_presence_of_pardon_through_a_purpose_of_baptism_does_not_make_actual_reception_superfluous:
  fixes prior reception :: "'t"
    and pardoned owesSatisfaction :: "'t \<Rightarrow> bool"
  assumes "pardoned prior"
    "owesSatisfaction prior"
    "\<not> owesSatisfaction reception"
  shows "pardoned prior \<and> prior \<noteq> reception"
  by (rule new_baptismal_benefits_are_possible_for_one_whose_guilt_was_already_remitted[where before=prior and after=reception and remitted=pardoned and owesSatisfaction=owesSatisfaction, OF assms(1-3)])

lemma the_analogy_of_the_eye_and_heel_excludes_a_universal_remedy_only_if_every_remedy_is_particular:
  fixes inherited actual :: "'f"
    and treated :: "'f \<Rightarrow> bool"
  assumes "treated inherited"
    "\<forall> x. treated x \<longrightarrow> x = inherited"
    "actual \<noteq> inherited"
  shows "treated inherited \<and> \<not> treated actual"
  using assms by blast

lemma the_universality_of_the_passions_healing_power_breaks_the_inference_from_particular_remedies:
  fixes inherited actual :: "'f"
    and belongsToOldLife healedByPassion :: "'f \<Rightarrow> bool"
  assumes "belongsToOldLife inherited \<and> belongsToOldLife actual"
    "\<forall> f. belongsToOldLife f \<longrightarrow> healedByPassion f"
    "inherited \<noteq> actual"
  shows "healedByPassion inherited \<and> healedByPassion actual \<and> inherited \<noteq> actual"
  using assms by blast

lemma the_universal_cleansing_of_ezekiels_oracle_applies_to_each_defilement_classed_with_the_old_life:
  fixes person :: "'p"
    and former remitted :: "'p \<Rightarrow> 'f \<Rightarrow> bool"
    and regenerates :: "'p \<Rightarrow> bool"
  assumes "regenerates person"
    "\<forall> p f. regenerates p \<longrightarrow> former p f \<longrightarrow> remitted p f"
  shows "\<forall> f. former person f \<longrightarrow> remitted person f"
proof (intro allI impI)
  fix f assume old: "former person f"
  show "remitted person f" by (rule regeneration_removes_faults_belonging_to_the_life_left_behind[OF assms(1) old assms(2)])
qed

lemma remitting_a_personal_debt_would_destroy_the_order_of_justice_only_if_no_other_satisfaction_could_count:
  fixes recipient :: "'p"
    and ordered personallyOwes hasCreditedSatisfaction :: "'p \<Rightarrow> bool"
  assumes "ordered recipient"
    "\<forall> p. ordered p \<longrightarrow> personallyOwes p \<or> hasCreditedSatisfaction p"
    "\<not> hasCreditedSatisfaction recipient"
  shows "personallyOwes recipient"
  using assms by blast

lemma the_satisfaction_shared_by_a_member_of_christ_sustains_justice_after_the_personal_debt_is_released:
  fixes recipient :: "'p"
    and shares satisfied owes :: "'p \<Rightarrow> bool"
  assumes "shares recipient"
    "\<forall> p. shares p \<longrightarrow> satisfied p"
    "\<forall> p. satisfied p \<longrightarrow> \<not> owes p"
  shows "shares recipient \<and> \<not> owes recipient"
proof
  show "shares recipient" by (rule assms(1))
  show "\<not> owes recipient" by (rule membership_in_christ_supplies_the_relation_by_which_his_satisfaction_is_applied_to_the_recipient[OF assms(1-3)])
qed

lemma the_washing_image_would_preclude_penal_release_only_if_its_known_resemblances_exhausted_its_effects:
  fixes release :: "'g"
    and effect signifies :: "'g \<Rightarrow> bool"
  assumes "\<forall> g. effect g \<longrightarrow> signifies g"
    "\<not> signifies release"
  shows "\<not> effect release"
  using assms by blast

lemma the_same_water_can_signify_cleansing_and_relief_by_distinct_properties:
  fixes cleansing relief :: "'g"
    and byWashing byCooling signified :: "'g \<Rightarrow> bool"
  assumes "byWashing cleansing \<and> byCooling relief"
    "\<forall> g. byWashing g \<longrightarrow> signified g"
    "\<forall> g. byCooling g \<longrightarrow> signified g"
    "cleansing \<noteq> relief"
  shows "signified cleansing \<and> signified relief \<and> cleansing \<noteq> relief"
  using assms by blast

lemma the_objection_against_later_human_judgment_identifies_liability_before_god_with_liability_to_people_harmed:
  fixes agent :: "'p"
    and owesGod owesCommunity :: "'p \<Rightarrow> bool"
  assumes "\<not> owesGod agent"
    "\<forall> p. owesCommunity p \<longrightarrow> owesGod p"
  shows "\<not> owesCommunity agent"
  using assms by blast

lemma remission_before_god_and_a_continuing_obligation_toward_an_injured_community_have_different_creditors:
  fixes agent :: "'p"
    and owesGod owesPeople injuredPeople :: "'p \<Rightarrow> bool"
  assumes "\<not> owesGod agent"
    "injuredPeople agent"
    "\<forall> p. injuredPeople p \<longrightarrow> owesPeople p"
  shows "(\<not> owesGod agent \<and> owesPeople agent) \<and> \<not> (\<forall> p. owesPeople p \<longrightarrow> owesGod p)"
  using assms by blast

lemma gratuitous_remission_in_the_romans_gloss_excludes_a_penal_price_for_a_recipient_sharing_christs_satisfaction:
  fixes person :: "'p"
    and shares discharged owes :: "'p \<Rightarrow> bool"
  assumes "shares person"
    "\<forall> p. shares p \<longrightarrow> discharged p"
    "\<forall> p. discharged p \<longrightarrow> \<not> owes p"
  shows "\<not> owes person"
  by (rule sufficient_satisfaction_through_christ_excludes_an_additional_penalty_as_a_price_of_baptism[OF assms(1-3)])

lemma the_greater_power_of_the_gift_would_imply_present_immortality_only_if_its_time_were_also_fixed:
  fixes recipient :: "'p"
    and underGift ultimatelyFreed freedNow :: "'p \<Rightarrow> bool"
  assumes "underGift recipient"
    "\<forall> p. underGift p \<longrightarrow> ultimatelyFreed p"
    "\<forall> p. ultimatelyFreed p \<longrightarrow> freedNow p"
  shows "freedNow recipient"
  using assms by blast

lemma the_defeat_of_a_penaltys_dominion_can_precede_its_final_disappearance:
  fixes present :: "'t"
    and experienced dominates :: "'t \<Rightarrow> bool"
  assumes "experienced present"
    "\<not> dominates present"
  shows "\<not> (\<forall> t. experienced t \<longrightarrow> dominates t)"
  using assms by blast

lemma extending_the_remission_of_the_personal_debt_to_every_inherited_bodily_condition_requires_an_additional_identification:
  fixes person :: "'p"
    and hasBodilyPenalty owesBeforeGod :: "'p \<Rightarrow> bool"
  assumes "\<not> owesBeforeGod person"
    "\<forall> p. hasBodilyPenalty p \<longrightarrow> owesBeforeGod p"
  shows "\<not> hasBodilyPenalty person"
  using assms by blast

lemma a_temporal_burden_can_remain_while_the_personal_liability_to_final_punishment_is_removed:
  fixes person :: "'p"
    and temporal finalLiability futureFreedom :: "'p \<Rightarrow> bool"
  assumes "temporal person \<and> \<not> finalLiability person"
    "futureFreedom person"
  shows "(temporal person \<and> futureFreedom person) \<and> \<not> (\<forall> p. temporal p \<longrightarrow> finalLiability p)"
  using assms by blast

lemma the_removed_cause_argument_needs_a_present_dependence_of_mortality_on_personal_guilt:
  fixes person :: "'p"
    and guilt mortality :: "'p \<Rightarrow> bool"
  assumes "\<not> guilt person"
    "\<forall> p. mortality p \<longrightarrow> guilt p"
  shows "\<not> mortality person"
  using assms by blast

lemma individual_reconciliation_can_precede_the_common_restoration_of_nature_on_aquinas_order_of_repair:
  fixes present future :: "'t"
    and personReconciled natureRestored bodilyDefect :: "'t \<Rightarrow> bool"
  assumes "personReconciled present \<and> bodilyDefect present"
    "natureRestored future"
    "\<forall> t. natureRestored t \<longrightarrow> \<not> bodilyDefect t"
  shows "(personReconciled present \<and> \<not> natureRestored present) \<and> present \<noteq> future"
  using assms by metis

lemma the_romans_gloss_distinguishes_the_presence_of_an_inclination_from_its_harming_the_regenerated_child:
  fixes child :: "'p"
    and inclination imputed :: "'p \<Rightarrow> bool"
  assumes "inclination child"
    "\<not> imputed child"
  shows "inclination child \<and> \<not> (\<forall> p. inclination p \<longrightarrow> imputed p)"
  using assms by blast

lemma the_opportunity_for_spiritual_victory_distinguishes_the_present_purpose_of_baptism_from_immediate_immortality:
  fixes present immediate :: "'s"
    and immortal contest wins :: "'s \<Rightarrow> bool"
  assumes "contest present"
    "immortal immediate"
    "\<forall> s. immortal s \<longrightarrow> \<not> contest s"
    "\<forall> s. wins s \<longrightarrow> contest s"
  shows "(\<not> contest immediate \<and> \<not> wins immediate) \<and> \<not> immortal present \<and> present \<noteq> immediate"
  by (rule immediate_immortality_at_baptism_would_remove_the_mortal_contest_and_its_possible_victory[OF assms(1-4)])

lemma immunity_from_present_affliction_and_the_ultimate_good_promised_in_christ_are_distinct_objects_of_intention:
  fixes ease life :: "'g"
    and temporal ultimate expected :: "'g \<Rightarrow> bool"
  assumes "temporal ease"
    "ultimate life"
    "\<forall> g. ultimate g \<longrightarrow> \<not> temporal g"
    "expected ease"
  shows "(expected ease \<and> \<not> ultimate ease) \<and> ease \<noteq> life \<and> \<not> (\<forall> g. expected g \<longrightarrow> ultimate g)"
  by (rule the_motive_to_receive_baptism_for_immediate_ease_differs_from_its_promised_good[where temporalEase=ease and eternalLife=life and perishes=temporal and promisedUltimate=ultimate and takenAsPrice=expected, OF assms(1-4)])

end
