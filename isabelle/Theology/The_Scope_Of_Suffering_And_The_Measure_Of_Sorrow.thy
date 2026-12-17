theory The_Scope_Of_Suffering_And_The_Measure_Of_Sorrow
  imports Moral_Virtue_Mean The_Goods_Of_The_Passion_And_The_Sense_Of_Figures
begin

lemma hilarys_language_of_completeness_requires_a_choice_of_what_is_being_counted:
  fixes particular :: "'k"
    and human endured :: "'k \<Rightarrow> bool"
  assumes "human particular"
    "\<forall> k. human k \<longrightarrow> endured k"
  shows "endured particular"
  using assms by blast

lemma every_genus_represented_and_one_species_omitted_make_the_two_readings_of_hilary_distinct:
  fixes genus :: "'k \<Rightarrow> 'g"
    and endured :: "'k \<Rightarrow> bool"
    and exceptionKind :: "'k"
    and chosenGenus :: "'g"
  assumes "\<forall> g. (\<exists> k. genus k = g \<and> endured k)"
    "\<not> endured exceptionKind"
  shows "(\<exists> k. genus k = chosenGenus \<and> endured k) \<and> \<not> (\<forall> k. endured k)"
proof -
  have scope: "(\<forall> g. \<exists> k. genus k = g \<and> endured k) \<and> \<not> (\<forall> k. endured k)" by (rule suffering_in_each_class_does_not_entail_suffering_every_individual_kind[where category=genus and endured=endured and omitted=exceptionKind, OF assms(1,2)])
  then show ?thesis by blast
qed

lemma the_parallel_from_exaltation_to_disfigurement_would_transfer_completeness_only_under_an_added_rule:
  fixes christ :: "'p"
    and fullGifts :: "'p \<Rightarrow> bool"
    and affliction :: "'k \<Rightarrow> bool"
    and endured :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "fullGifts christ"
    "\<forall> p k. fullGifts p \<longrightarrow> affliction k \<longrightarrow> endured p k"
  shows "\<forall> k. affliction k \<longrightarrow> endured christ k"
  using assms by blast

lemma extremes_of_rank_leave_open_different_counts_of_gifts_and_afflictions:
  fixes gifts sufferings :: "'t"
    and rank count :: "'t \<Rightarrow> nat"
  assumes "rank gifts = rank sufferings"
    "count gifts \<noteq> count sufferings"
  shows "(rank gifts = rank sufferings \<and> count gifts \<noteq> count sufferings) \<and> \<not> (\<forall> x y. rank x = rank y \<longrightarrow> count x = count y)"
  using assms by blast

lemma extending_the_reach_of_redemption_to_the_range_of_sufferings_requires_a_matching_premise:
  fixes redeemed :: "'s \<Rightarrow> bool"
    and endured :: "'g \<Rightarrow> bool"
    and requires :: "'s \<Rightarrow> 'g \<Rightarrow> bool"
  assumes "\<forall> s. redeemed s"
    "\<forall> g. (\<exists> s. requires s g)"
    "\<forall> s g. requires s g \<longrightarrow> redeemed s \<longrightarrow> endured g"
  shows "\<forall> g. endured g"
  using assms by blast

lemma a_single_sufficient_passion_precludes_the_need_for_distinct_sufferings_for_distinct_sins:
  fixes one :: "'m"
    and first second :: "'s"
    and sufficesFor :: "'m \<Rightarrow> 's \<Rightarrow> bool"
  assumes "first \<noteq> second"
    "\<forall> s. sufficesFor one s"
  shows "(sufficesFor one first \<and> sufficesFor one second) \<and> \<not> (\<forall> m a b. sufficesFor m a \<longrightarrow> sufficesFor m b \<longrightarrow> a = b)"
  using assms by blast

lemma john_gives_a_particular_counterexample_to_distribution_over_every_individual_suffering:
  fixes christ companion :: "'p"
    and instanceKind :: "'k"
    and underwent :: "'p \<Rightarrow> 'k \<Rightarrow> bool"
  assumes "underwent companion instanceKind \<and> \<not> underwent christ instanceKind"
  shows "(\<exists> k. underwent companion k \<and> \<not> underwent christ k) \<and> \<not> (\<forall> k. underwent christ k)"
  using assms by blast

lemma two_mutually_exclusive_species_prevent_a_universal_distribution_across_all_species:
  fixes first second :: "'k"
    and endured :: "'k \<Rightarrow> bool"
  assumes "endured first \<longrightarrow> \<not> endured second"
  shows "\<not> (\<forall> k. endured k)"
  using assms by blast

lemma the_comparison_with_martyrs_assumes_that_body_and_duration_determine_the_whole_ordering:
  fixes martyr christ :: "'p"
    and harsher longer suffersMore :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "harsher martyr christ \<and> longer martyr christ"
    "\<forall> p q. harsher p q \<longrightarrow> longer p q \<longrightarrow> suffersMore p q"
  shows "suffersMore martyr christ"
  using assms by blast

lemma a_comparison_which_holds_for_one_cause_need_not_hold_across_the_whole_suffering:
  fixes martyr christ :: "'p"
    and greaterExterior greaterTotal :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "greaterExterior martyr christ"
    "\<not> greaterTotal martyr christ"
  shows "\<not> (\<forall> p q. greaterExterior p q \<longrightarrow> greaterTotal p q)"
  using assms by blast

lemma identifying_virtue_with_absence_of_all_sorrow_would_rule_out_a_great_sorrow_in_christ:
  fixes christ :: "'p"
    and wise grieves :: "'p \<Rightarrow> bool"
  assumes "wise christ"
    "\<forall> p. wise p \<longrightarrow> \<not> grieves p"
  shows "\<not> grieves christ"
  using assms by blast

lemma sorrow_can_be_great_in_amount_and_still_agree_with_its_rational_measure:
  fixes ordinary actual due :: "nat"
  assumes "ordinary < actual"
    "actual = due"
  shows "ordinary < actual \<and> \<not> actual < due \<and> \<not> due < actual"
proof -
  have mean: "\<not> actual < due \<and> \<not> due < actual" by (rule agreement_with_measure[THEN iffD1, OF assms(2)])
  with assms(1) show ?thesis by blast
qed

lemma the_objection_from_sensitivity_requires_both_a_cross_state_measure_and_a_subject_capable_of_suffering:
  fixes candidate christ :: "'p"
    and moreSensitive greaterPain :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and suffers :: "'p \<Rightarrow> bool"
  assumes "moreSensitive candidate christ"
    "suffers candidate"
    "\<forall> p q. moreSensitive p q \<longrightarrow> suffers p \<longrightarrow> greaterPain p q"
  shows "greaterPain candidate christ"
  using assms by blast

lemma a_maximum_restricted_to_the_present_life_makes_no_comparison_with_suffering_outside_that_state:
  fixes christ separated :: "'p"
    and inThisLife :: "'p \<Rightarrow> bool"
    and exceeds :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "\<forall> p. inThisLife p \<longrightarrow> \<not> exceeds p christ"
    "exceeds separated christ"
  shows "\<not> inThisLife separated \<and> \<not> (\<forall> p. \<not> exceeds p christ)"
  using assms by blast

lemma ranking_sorrow_by_the_kind_of_good_forfeited_can_make_the_loss_of_grace_appear_greater:
  fixes sinner christ :: "'p"
    and grace life :: "'g"
    and loses :: "'p \<Rightarrow> 'g \<Rightarrow> bool"
    and better :: "'g \<Rightarrow> 'g \<Rightarrow> bool"
    and greaterGrief :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "loses sinner grace"
    "loses christ life"
    "better grace life"
    "\<forall> p q x y. loses p x \<longrightarrow> loses q y \<longrightarrow> better x y \<longrightarrow> greaterGrief p q"
  shows "greaterGrief sinner christ"
  using assms by blast

lemma grief_for_others_sins_gives_the_passion_an_object_beyond_the_loss_of_ones_own_life:
  fixes lifeLoss anothersSin :: "'e"
    and grievesOver :: "'e \<Rightarrow> bool"
  assumes "grievesOver lifeLoss"
    "grievesOver anothersSin"
    "anothersSin \<noteq> lifeLoss"
  shows "(grievesOver lifeLoss \<and> grievesOver anothersSin) \<and> \<not> (\<forall> e. grievesOver e \<longrightarrow> e = lifeLoss)"
  using assms by blast

lemma the_argument_from_innocence_needs_an_inference_from_innocence_to_a_smaller_total_burden:
  fixes christ offender :: "'p"
    and innocent guilty :: "'p \<Rightarrow> bool"
    and suffersMore :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "innocent christ"
    "guilty offender"
    "\<forall> p q. innocent p \<longrightarrow> guilty q \<longrightarrow> \<not> suffersMore p q"
  shows "\<not> suffersMore christ offender"
  using assms by blast

lemma innocence_can_remove_grief_for_ones_own_fault_while_leaving_a_distinct_ground_of_grief_in_undeserved_harm:
  fixes subject :: "'p"
    and innocent personalFault perceivedUndeserved grievesAtInjustice :: "'p \<Rightarrow> bool"
  assumes "innocent subject"
    "\<forall> p. innocent p \<longrightarrow> \<not> personalFault p"
    "perceivedUndeserved subject"
    "\<forall> p. perceivedUndeserved p \<longrightarrow> grievesAtInjustice p"
  shows "(\<not> personalFault subject \<and> grievesAtInjustice subject) \<and> \<not> (\<forall> p. grievesAtInjustice p \<longrightarrow> personalFault p)"
  using assms by blast

lemma sufficiency_of_the_least_suffering_makes_greater_suffering_superfluous_only_if_bare_efficacy_exhausts_the_end:
  fixes least greater :: "'m"
    and sufficient superfluous :: "'m \<Rightarrow> bool"
    and exceeds :: "'m \<Rightarrow> 'm \<Rightarrow> bool"
  assumes "sufficient least"
    "exceeds greater least"
    "\<forall> a b. sufficient a \<longrightarrow> exceeds b a \<longrightarrow> superfluous b"
  shows "superfluous greater"
  using assms by blast

lemma a_means_adequate_by_power_can_lack_the_further_proportion_specified_by_the_choice_of_justice:
  fixes least :: "'m"
    and adequateByPower proportionateAsHuman fulfillsChosenEnd :: "'m \<Rightarrow> bool"
  assumes "adequateByPower least"
    "\<not> proportionateAsHuman least"
    "\<forall> m. fulfillsChosenEnd m \<longrightarrow> proportionateAsHuman m"
  shows "(adequateByPower least \<and> \<not> fulfillsChosenEnd least) \<and> \<not> (\<forall> m. adequateByPower m \<longrightarrow> fulfillsChosenEnd m)"
  using assms by blast

lemma the_lament_appropriated_to_christ_has_a_named_speaker_and_a_qualified_range_of_comparison:
  fixes christ other :: "'p"
    and inRange :: "'p \<Rightarrow> bool"
    and equalSorrow :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
  assumes "inRange other"
    "\<not> (\<exists> p. inRange p \<and> equalSorrow p christ)"
  shows "\<not> equalSorrow other christ"
  using assms by blast

end
