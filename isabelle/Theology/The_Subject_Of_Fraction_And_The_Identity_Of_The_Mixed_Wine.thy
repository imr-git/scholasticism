theory The_Subject_Of_Fraction_And_The_Identity_Of_The_Mixed_Wine
  imports The_Matter_Of_Generation_And_The_Two_Senses_Of_Bread
begin

lemma excluding_the_physical_disposition_associated_with_a_break_would_exclude_breakability_on_the_objections_rule:
  fixes species :: "'e"
    and porous breakable :: "'e \<Rightarrow> bool"
  assumes "\<not> porous species"
    "\<forall> x. breakable x \<longrightarrow> porous x"
  shows "\<not> breakable species"
  using assms by blast

lemma the_assumed_persistence_of_density_and_rarity_can_preserve_the_porous_disposition_on_which_the_objection_relies:
  fixes species :: "'e"
    and densityProfile porous breakable :: "'e \<Rightarrow> bool"
  assumes "densityProfile species"
    "\<forall> x. densityProfile x \<longrightarrow> porous x"
    "\<forall> x. porous x \<longrightarrow> breakable x"
  shows "porous species \<and> breakable species"
  using assms by blast

lemma the_objection_from_sound_requires_sound_to_follow_the_breaking_and_the_species_to_be_incapable_of_sound:
  fixes species :: "'e"
    and breakable capableOfSound :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. breakable x \<longrightarrow> capableOfSound x"
    "\<not> capableOfSound species"
  shows "\<not> breakable species"
  using assms by blast

lemma preserved_density_can_furnish_the_hardness_that_underwrites_the_expected_sound:
  fixes species :: "'e"
    and dense hard resonant :: "'e \<Rightarrow> bool"
  assumes "dense species"
    "\<forall> x. dense x \<longrightarrow> hard x"
    "\<forall> x. hard x \<longrightarrow> resonant x"
  shows "\<exists> x. dense x \<and> hard x \<and> resonant x"
  using assms by blast

lemma the_appeal_to_john_and_berengar_would_assign_fracture_to_the_body_if_the_predicates_of_eating_and_breaking_had_one_subject_in_one_mode:
  fixes body :: "'e"
    and eaten chewed broken :: "'e \<Rightarrow> bool"
  assumes "eaten body"
    "\<forall> x. eaten x \<longrightarrow> chewed x"
    "\<forall> x. chewed x \<longrightarrow> broken x"
  shows "broken body"
  using assms by blast

lemma the_real_reception_confessed_by_berengar_allows_the_fracture_to_be_referred_to_the_species:
  fixes body species :: "'e"
    and handled fractured :: "'e \<Rightarrow> bool"
  assumes "handled body"
    "\<not> fractured body"
    "fractured species"
  shows "(\<exists> x. handled x \<and> \<not> fractured x) \<and> (\<exists> x. fractured x) \<and> body \<noteq> species"
  by (rule berengars_description_of_handling_and_of_breaking_does_not_require_identical_subjects_of_all_the_predicates[where body=body and species=species and trulyHandled=handled and trulyBroken=fractured, OF assms(1-3)])

lemma the_observed_quantitative_division_must_fall_on_the_species_after_bread_and_the_glorified_body_are_excluded:
  fixes bread body species :: "'e"
    and divided :: "'e \<Rightarrow> bool"
  assumes "\<exists> x. divided x"
    "\<forall> x. divided x \<longrightarrow> x = bread \<or> x = body \<or> x = species"
    "\<not> divided bread"
    "\<not> divided body"
  shows "divided species"
  using assms by metis

lemma a_true_break_of_the_species_can_signify_an_earlier_passion_while_the_risen_body_receives_no_new_break:
  fixes species body :: "'e"
    and passion :: "'h"
    and broken incorruptible :: "'e \<Rightarrow> bool"
    and signifies :: "'e \<Rightarrow> 'h \<Rightarrow> bool"
  assumes "broken species"
    "incorruptible body"
    "\<forall> x. incorruptible x \<longrightarrow> \<not> broken x"
    "\<forall> x. x = species \<longrightarrow> broken x \<longrightarrow> signifies x passion"
  shows "(broken species \<and> \<not> broken body \<and> species \<noteq> body) \<and> signifies species passion"
proof -
  have difference: "broken species \<and> \<not> broken body \<and> species \<noteq> body"
    by (rule a_true_breaking_of_the_species_leaves_the_incorruptible_body_undivided[where species=species and body=body and broken=broken and incorruptible=incorruptible, OF assms(1-3)])
  from difference assms(4) show ?thesis by blast
qed

lemma a_demand_for_transfer_of_the_numerically_same_quality_would_exclude_mixing_if_transfer_between_subjects_is_impossible:
  fixes added :: "'e"
    and receivesSame mixes :: "'e \<Rightarrow> bool"
  assumes "\<forall> x. mixes x \<longrightarrow> receivesSame x"
    "\<not> receivesSame added"
  shows "\<not> mixes added"
  using assms by blast

lemma a_new_subject_can_acquire_the_same_flavor_without_the_numerically_same_accident_migrating_between_subjects:
  fixes prior received :: "'q"
    and bearer :: "'q \<Rightarrow> 's"
    and flavor :: "'q \<Rightarrow> 'f"
  assumes "bearer prior \<noteq> bearer received"
    "flavor prior = flavor received"
  shows "prior \<noteq> received \<and> flavor prior = flavor received"
  using assms by metis

lemma if_mixture_required_unification_with_either_bare_accidents_or_the_incorruptible_blood_then_excluding_both_would_exclude_mixture:
  fixes mixture withBareQualities withBlood :: "bool"
  assumes "mixture \<longrightarrow> withBareQualities \<or> withBlood"
    "\<not> withBareQualities"
    "\<not> withBlood"
  shows "\<not> mixture"
  using assms by blast

lemma one_continuous_dimension_can_have_two_portions_with_different_modes_of_subsistence:
  fixes mixed intact :: "'p"
    and extent :: "'p \<Rightarrow> 'l"
    and inSubject :: "'p \<Rightarrow> bool"
  assumes "extent mixed = extent intact"
    "inSubject mixed \<and> \<not> inSubject intact"
  shows "extent mixed = extent intact \<and> mixed \<noteq> intact \<and> \<not> (\<forall> x y. extent x = extent y \<longrightarrow> (inSubject x \<longleftrightarrow> inSubject y))"
  using assms by metis

lemma the_analogy_to_blessed_water_would_consecrate_added_wine_only_if_contact_transferred_substantial_consecration:
  fixes added :: "'e"
    and contacts consecrated becomesBlood :: "'e \<Rightarrow> bool"
  assumes "contacts added"
    "\<forall> x. contacts x \<longrightarrow> consecrated x"
    "\<forall> x. consecrated x \<longrightarrow> becomesBlood x"
  shows "becomesBlood added"
  using assms by blast

lemma contact_of_the_added_wine_with_the_dimensions_of_the_sign_does_not_provide_contact_with_the_bodys_proper_dimensions_or_a_new_consecration:
  fixes added :: "'e"
    and touchesSign touchesBody newlyConsecrated :: "'e \<Rightarrow> bool"
  assumes "touchesSign added"
    "\<not> touchesBody added"
    "\<not> newlyConsecrated added"
  shows "(touchesSign added \<and> \<not> touchesBody added) \<and> \<not> (\<forall> x. touchesSign x \<longrightarrow> newlyConsecrated x)"
  using assms by blast

lemma universal_diffusion_of_every_addition_would_make_the_loss_of_the_original_numerical_identity_global:
  fixes reached unchanged :: "'p \<Rightarrow> bool"
  assumes "\<forall> p. reached p"
    "\<forall> p. reached p \<longrightarrow> \<not> unchanged p"
  shows "\<not> (\<exists> p. unchanged p)"
  using assms by blast

lemma when_an_addition_reaches_only_one_portion_the_presence_test_has_different_results_in_the_two_portions:
  fixes changed untouched :: "'p"
    and numericallySame remainsPresent :: "'p \<Rightarrow> bool"
  assumes "\<not> numericallySame changed"
    "numericallySame untouched"
    "\<forall> p. remainsPresent p \<longleftrightarrow> numericallySame p"
  shows "\<not> remainsPresent changed \<and> remainsPresent untouched"
  by (rule loss_of_wine_species_in_one_portion_need_not_affect_another_portion[where changed=changed and untouched=untouched and wineSpecies=numericallySame and remainsPresence=remainsPresent, OF assms(1-3)])

lemma an_observation_of_genuine_mixing_both_before_and_after_consecration_refutes_the_exclusion_of_all_later_mixing:
  fixes before after :: "'t"
    and addition :: "'e"
    and mixes :: "'t \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "mixes before addition"
    "mixes after addition"
  shows "(\<exists> x. mixes before x \<and> mixes after x) \<and> \<not> (\<forall> x. \<not> mixes after x)"
  using assms by blast

lemma preserving_the_species_of_wine_is_insufficient_when_the_identifying_numerical_species_of_this_consecration_is_lost:
  fixes mingled :: "'p"
    and stillWine sameConsecratedWine presence :: "'p \<Rightarrow> bool"
  assumes "stillWine mingled"
    "\<not> sameConsecratedWine mingled"
    "\<forall> p. presence p \<longrightarrow> sameConsecratedWine p"
  shows "(stillWine mingled \<and> \<not> presence mingled) \<and> \<not> (\<forall> p. stillWine p \<longrightarrow> presence p)"
  using assms by blast

end
