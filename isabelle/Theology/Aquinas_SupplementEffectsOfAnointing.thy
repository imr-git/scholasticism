theory Aquinas_SupplementEffectsOfAnointing
  imports Aquinas_SupplementWordsAndPrayerInAnointing
begin

lemma the_need_for_penance_excludes_anointing_as_a_remissive_cause_only_if_the_two_are_mutually_exclusive:
  fixes caseAtHand :: "'e"
    and needsPenance forgivenThroughAnointing :: "'e \<Rightarrow> bool"
  assumes "needsPenance caseAtHand"
      "(\<forall> c. forgivenThroughAnointing c \<longrightarrow> \<not> needsPenance c)"
  shows "\<not> forgivenThroughAnointing caseAtHand"
  using assms by blast

lemma the_three_denials_cover_all_remission_only_under_the_objectors_exhaustive_division:
  fixes rite :: "'e"
    and remits removesStain cancelsPenalty removesDisposition :: "'e \<Rightarrow> bool"
  assumes "\<not> removesStain rite \<and> \<not> cancelsPenalty rite \<and> \<not> removesDisposition rite"
      "(\<forall> x. remits x \<longrightarrow> removesStain x \<or> cancelsPenalty x \<or> removesDisposition x)"
  shows "\<not> remits rite"
  using assms by blast

lemma the_duration_of_a_sequence_excludes_an_instantaneous_effect_only_under_an_equal_duration_rule:
  fixes rite :: "'e"
    and remission :: "'f"
    and takesTime :: "'e \<Rightarrow> bool"
    and extendedEffect :: "'f \<Rightarrow> bool"
    and produces :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "takesTime rite"
      "\<not> extendedEffect remission"
      "(\<forall> r e. takesTime r \<longrightarrow> produces r e \<longrightarrow> extendedEffect e)"
  shows "\<not> produces rite remission"
  using assms by blast

lemma the_conditional_in_james_provides_forgiveness_for_a_sick_recipient_with_sin:
  fixes recipient :: "'e"
    and inSin forgiven :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. inSin x \<longrightarrow> forgiven x)"
      "inSin recipient"
  shows "forgiven recipient"
  using assms by blast

lemma a_new_law_sacrament_is_ordered_to_forgiveness_through_the_grace_it_confers:
  fixes anointing :: "'e"
    and newLaw confersGrace worksForRemission :: "'e \<Rightarrow> bool"
  assumes "newLaw anointing"
      "(\<forall> x. newLaw x \<longrightarrow> confersGrace x)"
      "(\<forall> x. confersGrace x \<longrightarrow> worksForRemission x)"
  shows "worksForRemission anointing"
  using assms by blast

datatype spiritual_condition_at_anointing =
  SpiritualCondition (weakened_at_anointing: bool) (guilt_at_anointing: bool) (habit_at_anointing: bool)

fun after_unobstructed_anointing where
  "after_unobstructed_anointing (SpiritualCondition w g h) = SpiritualCondition False False h"

lemma overcoming_weakness_removes_existing_guilt_conditionally_and_keeps_acquired_habits_distinct:
  "\<not> weakened_at_anointing (after_unobstructed_anointing s) \<and>
   ((guilt_at_anointing s \<noteq> guilt_at_anointing (after_unobstructed_anointing s)) \<longleftrightarrow> guilt_at_anointing s) \<and>
   habit_at_anointing (after_unobstructed_anointing s) = habit_at_anointing s \<and>
   (\<exists>t. weakened_at_anointing t \<and> \<not> guilt_at_anointing t \<and>
       \<not> weakened_at_anointing (after_unobstructed_anointing t) \<and> habit_at_anointing (after_unobstructed_anointing t))"
proof -
  have witness: "weakened_at_anointing (SpiritualCondition True False True) \<and>
      \<not> guilt_at_anointing (SpiritualCondition True False True) \<and>
      \<not> weakened_at_anointing (after_unobstructed_anointing (SpiritualCondition True False True)) \<and>
      habit_at_anointing (after_unobstructed_anointing (SpiritualCondition True False True))" by simp
  have example_case: "\<exists>t. weakened_at_anointing t \<and> \<not> guilt_at_anointing t \<and>
     \<not> weakened_at_anointing (after_unobstructed_anointing t) \<and> habit_at_anointing (after_unobstructed_anointing t)"
    by (rule exI[of _ "SpiritualCondition True False True"], rule witness)
  show ?thesis using example_case by (cases s) auto
qed

lemma remission_obtained_through_another_sacrament_can_preserve_penitential_intention_without_actual_reception:
  fixes person :: "'e"
    and forgivenOtherwise actualPenance intendsPenance :: "'e \<Rightarrow> bool"
  assumes "forgivenOtherwise person"
      "\<not> actualPenance person"
      "(\<forall> x. forgivenOtherwise x \<longrightarrow> intendsPenance x)"
  shows "intendsPenance person \<and> \<not> actualPenance person"
  using assms by blast

lemma an_unchanged_assigned_penance_and_acquired_disposition_are_compatible_with_a_reduced_burden:
  fixes earlierBurden laterBurden assignedBefore assignedAfter :: "nat"
    and previousHabit remainsHabit :: "bool"
  assumes "laterBurden < earlierBurden"
      "assignedAfter = assignedBefore"
      "previousHabit \<and> remainsHabit"
  shows "assignedAfter = assignedBefore \<and> laterBurden \<noteq> earlierBurden \<and> remainsHabit"
  using assms by auto

lemma a_sequence_with_distinct_stages_can_have_one_final_stage_at_which_the_effect_occurs:
  fixes first last :: "nat"
    and graceAt :: "nat \<Rightarrow> bool"
  assumes "first < last"
      "(\<forall> t. graceAt t \<longleftrightarrow> t = last)"
  shows "\<not> graceAt first \<and> graceAt last"
  using assms by auto

lemma a_spiritual_medicine_excludes_a_bodily_effect_only_if_every_effect_must_be_its_principal_target:
  fixes rite :: "'e"
    and health :: "'f"
    and spiritualMedicine :: "'e \<Rightarrow> bool"
    and spiritual :: "'f \<Rightarrow> bool"
    and produces :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "spiritualMedicine rite"
      "\<not> spiritual health"
      "(\<forall> x e. spiritualMedicine x \<longrightarrow> produces x e \<longrightarrow> spiritual e)"
  shows "\<not> produces rite health"
  using assms by blast

lemma the_unrecovered_devout_recipient_excludes_an_unconditional_health_effect:
  fixes recipient :: "'e"
    and devout restoredHealth :: "'e \<Rightarrow> bool"
  assumes "devout recipient"
      "\<not> restoredHealth recipient"
  shows "\<not> ((\<forall> x. devout x \<longrightarrow> restoredHealth x))"
  using assms by blast

lemma attribution_to_prayer_excludes_attribution_to_the_sacrament_only_under_a_separation_premise:
  fixes health :: "'e"
    and attributedToPrayer attributedToRite :: "'e \<Rightarrow> bool"
  assumes "attributedToPrayer health"
      "(\<forall> x. attributedToPrayer x \<longrightarrow> \<not> attributedToRite x)"
  shows "\<not> attributedToRite health"
  using assms by blast

lemma the_healings_in_mark_support_a_later_capacity_if_the_churchs_effective_power_does_not_diminish:
  fixes beforePassion afterPassion :: "'e"
    and bodilyHealing :: "'f"
    and possibleThrough :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "possibleThrough beforePassion bodilyHealing"
      "(\<forall> e. possibleThrough beforePassion e \<longrightarrow> possibleThrough afterPassion e)"
  shows "possibleThrough afterPassion bodilyHealing"
  using assms by blast

lemma the_parallel_of_washing_and_healing_depends_on_both_outward_action_and_inward_signification:
  fixes baptism anointing :: "'e"
    and cleansing healing :: "'f"
    and outward inward :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "outward baptism cleansing \<and> inward baptism cleansing"
      "outward anointing healing"
      "(\<forall> r e. outward r e \<longrightarrow> inward r e)"
  shows "inward anointing healing \<and> inward baptism cleansing"
  using assms by blast

lemma bodily_recovery_is_equivalent_to_advancing_the_spiritual_end_for_an_unobstructed_recipient:
  fixes helped other :: "'e"
    and clearRecipient furthersSpiritualHealing recovers :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. recovers x \<longrightarrow> furthersSpiritualHealing x)"
      "(\<forall> x. clearRecipient x \<longrightarrow> furthersSpiritualHealing x \<longrightarrow> recovers x)"
      "clearRecipient helped \<and> clearRecipient other"
      "furthersSpiritualHealing helped \<and> \<not> furthersSpiritualHealing other"
  shows "((\<forall> x. clearRecipient x \<longrightarrow> (recovers x \<longleftrightarrow> furthersSpiritualHealing x))) \<and> recovers helped \<and> \<not> recovers other"
  using assms by blast

lemma establishing_a_spiritual_principal_end_leaves_open_the_existence_of_secondary_bodily_effects:
  fixes health :: "'e"
    and principalEffect spiritualEffect secondaryEffect :: "'e \<Rightarrow> bool"
  assumes "\<not> spiritualEffect health"
      "(\<forall> e. principalEffect e \<longrightarrow> spiritualEffect e)"
      "secondaryEffect health"
  shows "\<not> principalEffect health \<and> secondaryEffect health"
  using assms by blast

lemma an_efficacy_attributed_to_prayer_can_belong_to_the_rite_through_its_constitutive_form:
  fixes rite prayer :: "'e"
    and healing :: "'f"
    and isFormOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and efficacyFor :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "isFormOf prayer rite"
      "efficacyFor prayer healing"
      "(\<forall> x r e. isFormOf x r \<longrightarrow> efficacyFor x e \<longrightarrow> efficacyFor r e)"
  shows "efficacyFor rite healing"
  using assms by blast

lemma the_distinction_between_anointed_and_unanointed_yields_a_character_only_if_every_ritual_distinction_is_a_character:
  fixes rite :: "'e"
    and distinguishesRecipients imprintsCharacter :: "'e \<Rightarrow> bool"
  assumes "distinguishesRecipients rite"
      "(\<forall> x. distinguishesRecipients x \<longrightarrow> imprintsCharacter x)"
  shows "imprintsCharacter rite"
  using assms by blast

lemma the_oil_in_orders_and_confirmation_creates_a_character_argument_only_with_an_invariance_assumption:
  fixes confirmation anointing :: "'e"
    and usesOil marksCharacter :: "'e \<Rightarrow> bool"
  assumes "usesOil confirmation \<and> usesOil anointing \<and> marksCharacter confirmation"
      "(\<forall> x y. usesOil x \<longrightarrow> usesOil y \<longrightarrow> marksCharacter x \<longrightarrow> marksCharacter y)"
  shows "marksCharacter anointing"
  using assms by blast

lemma character_would_occupy_the_intermediate_place_if_it_were_the_only_available_reality_and_sign:
  fixes character :: "'e"
    and middle :: "'e \<Rightarrow> bool"
  assumes "(\<exists> x. middle x)"
      "(\<forall> x. middle x \<longrightarrow> x = character)"
  shows "middle character"
  using assms by metis

lemma the_repeatability_of_anointing_excludes_character_under_the_rule_for_character_imprinting_rites:
  fixes rite :: "'e"
    and repeatable imprintsCharacter :: "'e \<Rightarrow> bool"
  assumes "repeatable rite"
      "(\<forall> x. imprintsCharacter x \<longrightarrow> \<not> repeatable x)"
  shows "\<not> imprintsCharacter rite"
  using assms by blast

lemma a_rite_for_departure_does_not_need_a_new_distinction_of_status_for_action_in_the_present_church:
  fixes rite :: "'e"
    and ordersToPresentFunctions confersCharacter :: "'e \<Rightarrow> bool"
  assumes "\<not> ordersToPresentFunctions rite"
      "(\<forall> x. confersCharacter x \<longrightarrow> ordersToPresentFunctions x)"
  shows "\<not> confersCharacter rite"
  using assms a_purely_remedial_rite_does_not_imprint_a_character by metis

lemma a_difference_of_ritual_history_need_not_be_a_difference_in_ecclesial_competence:
  fixes first second :: "'e"
    and anointed designatedForOffice :: "'e \<Rightarrow> bool"
  assumes "anointed first \<and> \<not> anointed second"
      "designatedForOffice first \<longleftrightarrow> designatedForOffice second"
  shows "\<not> ((\<forall> x y. (designatedForOffice x \<longleftrightarrow> designatedForOffice y) \<longrightarrow> (anointed x \<longleftrightarrow> anointed y)))"
  using assms by blast

lemma two_anointings_can_differ_in_whether_they_designate_the_recipient_for_a_sacred_action:
  fixes consecration medication :: "'e"
    and usesOil deputes :: "'e \<Rightarrow> bool"
  assumes "usesOil consecration \<and> usesOil medication"
      "deputes consecration \<and> \<not> deputes medication"
  shows "\<not> ((\<forall> x y. usesOil x \<longrightarrow> usesOil y \<longrightarrow> (deputes x \<longleftrightarrow> deputes y)))"
  using assms by blast

lemma interior_devotion_provides_a_distinct_candidate_for_reality_and_sign:
  fixes devotion character :: "'e"
    and realityAndSign :: "'e \<Rightarrow> bool"
  assumes "realityAndSign devotion"
      "devotion \<noteq> character"
  shows "\<not> ((\<forall> x. realityAndSign x \<longrightarrow> x = character))"
  using assms by blast

end
