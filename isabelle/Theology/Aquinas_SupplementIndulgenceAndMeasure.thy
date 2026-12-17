theory Aquinas_SupplementIndulgenceAndMeasure
  imports Aquinas_SupplementReleaseFromCensure
begin

lemma a_requirement_of_exact_penal_measure_would_exclude_remission_only_if_the_same_person_had_to_bear_every_part:
  fixes offense personalBurden otherPayment :: "nat"
  assumes "personalBurden + otherPayment = offense"
      "0 < otherPayment"
  shows "personalBurden < offense"
  using assms by simp

lemma a_subordinate_cannot_cancel_a_divinely_assessed_debt_by_his_own_authority_under_the_nonoverride_rule:
  fixes debt :: "'e"
    and assessedByGod canceledByInferiorAlone :: "'e \<Rightarrow> bool"
  assumes "assessedByGod debt"
      "(\<forall> x. assessedByGod x \<longrightarrow> \<not> canceledByInferiorAlone x)"
  shows "\<not> canceledByInferiorAlone debt"
  using assms by blast

lemma christological_exclusivity_would_bar_an_indulgence_only_if_it_produced_the_sacramental_effect_without_a_sacrament:
  fixes distributor christ :: "'e"
    and actsByExcellence grantsIndulgence :: "'e \<Rightarrow> bool"
  assumes "distributor \<noteq> christ"
      "(\<forall> x. actsByExcellence x \<longrightarrow> x = christ)"
      "(\<forall> x. grantsIndulgence x \<longrightarrow> actsByExcellence x)"
  shows "\<not> grantsIndulgence distributor"
  using assms by blast

lemma removal_of_the_personal_exercise_would_frustrate_the_remedial_end_only_if_no_other_preventive_good_were_available:
  fixes grant :: "'e"
    and removesExercise offersOtherRemedy preservesRemedy :: "'e \<Rightarrow> bool"
  assumes "removesExercise grant"
      "\<not> offersOtherRemedy grant"
      "(\<forall> x. removesExercise x \<longrightarrow> preservesRemedy x \<longrightarrow> offersOtherRemedy x)"
  shows "\<not> preservesRemedy grant"
  using assms by blast

lemma the_pauline_instance_reaches_a_later_office_only_under_a_comparable_authority_to_distribute:
  fixes paul pontiff :: "'e"
    and remitsInChrist :: "'e \<Rightarrow> bool"
    and atLeastAsMuchPower :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "remitsInChrist paul"
      "atLeastAsMuchPower pontiff paul"
      "(\<forall> x y. atLeastAsMuchPower x y \<longrightarrow> remitsInChrist y \<longrightarrow> remitsInChrist x)"
  shows "remitsInChrist pontiff"
  using assms by blast

lemma ecclesial_approval_excludes_utter_inefficacy_under_the_stated_authority_principle:
  fixes indulgences :: "'e"
    and universallyApproved whollyIneffective :: "'e \<Rightarrow> bool"
  assumes "universallyApproved indulgences"
      "(\<forall> x. universallyApproved x \<longrightarrow> \<not> whollyIneffective x)"
  shows "\<not> whollyIneffective indulgences"
  using assms by blast

lemma substituted_payment_preserves_the_total_even_when_the_debtor_bears_less_than_the_total:
  fixes debt ownShare vicariousShare :: "nat"
  assumes "ownShare + vicariousShare = debt"
      "0 < vicariousShare"
  shows "ownShare < debt \<and> ownShare + vicariousShare = debt"
  using assms by simp

lemma receiving_a_means_of_payment_can_extinguish_a_debt_without_reducing_its_original_assessment:
  fixes assessed received :: "nat"
  assumes "assessed \<le> received"
  shows "assessed - received = 0"
  using assms by simp

lemma application_of_common_satisfaction_can_reduce_the_debt_without_a_new_sacramental_absolution:
  fixes penitent :: "'e"
    and work :: "'f"
    and common :: "'f \<Rightarrow> bool"
    and assigned credited :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and debtReduced receivesNewSacramentalAbsolution :: "'e \<Rightarrow> bool"
  assumes "common work"
      "assigned work penitent"
      "(\<forall> w p. common w \<longrightarrow> assigned w p \<longrightarrow> credited w p)"
      "(\<forall> w p. credited w p \<longrightarrow> debtReduced p)"
      "\<not> receivesNewSacramentalAbsolution penitent"
  shows "debtReduced penitent \<and> \<not> receivesNewSacramentalAbsolution penitent"
  using assms satisfaction_assigned_from_a_common_stock_can_be_credited_to_an_individual by metis

lemma the_affection_for_a_pious_cause_can_supply_a_preventive_benefit_through_disposition_to_grace:
  fixes recipient :: "'e"
    and devotedToCause disposedToGrace helpedAgainstSin :: "'e \<Rightarrow> bool"
  assumes "devotedToCause recipient"
      "(\<forall> x. devotedToCause x \<longrightarrow> disposedToGrace x)"
      "(\<forall> x. disposedToGrace x \<longrightarrow> helpedAgainstSin x)"
  shows "helpedAgainstSin recipient"
  using assms by blast

lemma a_sacramental_limit_would_bound_an_indulgence_only_if_both_quantities_were_set_in_the_same_way:
  fixes confessionalLimit proclaimed actual :: "nat"
  assumes "actual \<le> confessionalLimit"
      "confessionalLimit < proclaimed"
  shows "actual < proclaimed"
  using assms by simp

lemma making_debt_reduction_the_only_end_would_neglect_works_ordered_to_a_different_reward:
  fixes work :: "'e"
    and increasesEssentialReward chosenForImmediateDebt :: "'e \<Rightarrow> bool"
  assumes "increasesEssentialReward work"
      "\<not> chosenForImmediateDebt work"
  shows "\<not> ((\<forall> x. increasesEssentialReward x \<longrightarrow> chosenForImmediateDebt x))"
  using assms by blast

lemma three_equal_fixed_thirds_cover_one_original_debt_if_each_is_awarded_in_full:
  fixes oneThird initial :: "nat"
  assumes "initial = oneThird + oneThird + oneThird"
  shows "initial - (oneThird + oneThird + oneThird) = 0"
  using assms by simp

lemma a_flat_announced_measure_can_be_equal_for_visitors_with_unequal_journeys:
  fixes nearby distant :: "'e"
    and miles announced :: "'e \<Rightarrow> nat"
  assumes "miles nearby < miles distant"
      "announced nearby = announced distant"
  shows "\<not> ((\<forall> x y. miles x < miles y \<longrightarrow> announced x < announced y))"
  using assms by fastforce

lemma identifying_the_cause_for_distribution_with_a_ceiling_on_the_amount_would_exclude_the_announced_excess:
  fixes fairValue announced actual :: "nat"
  assumes "actual \<le> fairValue"
      "fairValue < announced"
  shows "actual < announced"
  using assms by simp

lemma truthful_announcement_of_a_specified_measure_excludes_a_smaller_effect_under_its_qualifications:
  fixes announced actual :: "nat"
    and truthful :: "bool"
  assumes "truthful"
      "truthful \<longrightarrow> actual = announced"
  shows "\<not> actual < announced"
  using assms by simp

lemma the_universal_imputation_of_grave_false_preaching_fails_if_there_is_one_faithful_preacher:
  fixes preacher :: "'e"
    and faithfullyPreaches gravelyFalsifies :: "'e \<Rightarrow> bool"
  assumes "faithfullyPreaches preacher"
      "(\<forall> x. faithfullyPreaches x \<longrightarrow> \<not> gravelyFalsifies x)"
  shows "\<not> ((\<forall> x. gravelyFalsifies x))"
  using assms by blast

lemma a_grant_can_confer_its_declared_share_even_when_the_distributor_acts_imprudently:
  fixes grant :: "'e"
    and validAllocation imprudentlyDistributed givesFullEffect :: "'e \<Rightarrow> bool"
  assumes "validAllocation grant"
      "imprudentlyDistributed grant"
      "(\<forall> x. validAllocation x \<longrightarrow> givesFullEffect x)"
  shows "imprudentlyDistributed grant \<and> givesFullEffect grant"
  using assms by blast

lemma an_act_can_be_inferior_for_immediate_debt_reduction_and_superior_for_essential_reward:
  fixes work grant :: "'e"
    and relief merit :: "'e \<Rightarrow> nat"
  assumes "relief work < relief grant"
      "merit grant < merit work"
  shows "\<not> ((\<forall> x y. relief x < relief y \<longrightarrow> merit x \<le> merit y))"
  using assms by fastforce

lemma equal_donations_can_satisfy_one_contributors_fitting_measure_and_fall_short_of_anothers:
  fixes gift poorMeasure richMeasure :: "nat"
  assumes "poorMeasure \<le> gift"
      "gift < richMeasure"
  shows "poorMeasure < richMeasure \<and> \<not> richMeasure \<le> gift"
  using assms by auto

lemma a_single_award_per_period_and_a_recurring_award_diverge_on_a_second_visit:
  fixes visits oneAward :: "nat"
  assumes "visits = 2"
      "0 < oneAward"
  shows "oneAward < visits * oneAward"
  using assms by simp

lemma a_valid_cause_can_link_the_donors_intention_to_the_recipient_without_setting_the_numeric_amount:
  fixes first second :: "'e"
    and piousCause :: "'e \<Rightarrow> bool"
    and causeValue credit :: "'e \<Rightarrow> nat"
  assumes "piousCause first \<and> piousCause second"
      "causeValue first = causeValue second"
      "credit first \<noteq> credit second"
  shows "\<not> ((\<forall> x y. piousCause x \<longrightarrow> piousCause y \<longrightarrow> causeValue x = causeValue y \<longrightarrow> credit x = credit y))"
  using assms by blast

lemma sale_of_a_spiritual_good_for_a_temporal_price_is_excluded_under_the_objections_classification:
  fixes transaction :: "'e"
    and spiritualForTemporal simoniacal permissible :: "'e \<Rightarrow> bool"
  assumes "spiritualForTemporal transaction"
      "(\<forall> x. spiritualForTemporal x \<longrightarrow> simoniacal x)"
      "(\<forall> x. simoniacal x \<longrightarrow> \<not> permissible x)"
  shows "\<not> permissible transaction"
  using assms by blast

lemma the_argument_from_more_necessary_spiritual_aid_needs_both_an_absence_claim_and_a_monotonicity_rule:
  fixes spiritual temporal :: "'e"
    and moreNecessary :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and possibleOccasion :: "'e \<Rightarrow> bool"
  assumes "moreNecessary spiritual temporal"
      "\<not> possibleOccasion spiritual"
      "(\<forall> x y. moreNecessary x y \<longrightarrow> possibleOccasion y \<longrightarrow> possibleOccasion x)"
  shows "\<not> possibleOccasion temporal"
  using assms by blast

lemma ecclesial_practice_supplies_an_instance_of_a_temporal_work_attached_to_a_grant:
  fixes alms :: "'e"
    and bodilyOrMaterial attachedToGrant :: "'e \<Rightarrow> bool"
  assumes "bodilyOrMaterial alms"
      "attachedToGrant alms"
  shows "(\<exists> x. bodilyOrMaterial x \<and> attachedToGrant x)"
  using assms by blast

lemma an_historical_grant_for_prayer_refutes_the_absence_of_grants_for_purely_spiritual_works:
  fixes prayer :: "'e"
    and purelySpiritual grantAttached :: "'e \<Rightarrow> bool"
  assumes "purelySpiritual prayer"
      "grantAttached prayer"
  shows "\<not> ((\<forall> x. purelySpiritual x \<longrightarrow> \<not> grantAttached x))"
  using assms by blast

end
