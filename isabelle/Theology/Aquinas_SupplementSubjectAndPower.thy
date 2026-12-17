theory Aquinas_SupplementSubjectAndPower
  imports Aquinas_SupplementFiveReceptacles
begin

lemma including_imagination_in_a_list_of_retained_powers_implies_sensory_survival_only_under_one_reading_of_retained:
  fixes imagination :: "'e"
    and carriedWithSoul actuallyRetained sensory :: "'e \<Rightarrow> bool"
  assumes "carriedWithSoul imagination \<and> sensory imagination"
      "(\<forall> p. carriedWithSoul p \<longrightarrow> actuallyRetained p)"
  shows "(\<exists> p. sensory p \<and> actuallyRetained p)"
  using assms by blast

lemma preserving_what_the_text_calls_sense_proves_preservation_of_external_sense_only_if_the_term_is_univocal:
  fixes citedExpression :: "'e"
    and stillPresent externalSense :: "'e \<Rightarrow> bool"
  assumes "stillPresent citedExpression"
      "externalSense citedExpression"
  shows "(\<exists> p. stillPresent p \<and> externalSense p)"
  using assms by blast

lemma an_essential_property_or_a_natural_property_of_a_surviving_subject_will_remain_if_both_rules_apply_to_the_same_subject:
  fixes power :: "'e"
    and essential natural persists :: "'e \<Rightarrow> bool"
  assumes "essential power \<or> natural power"
      "(\<forall> p. essential p \<longrightarrow> persists p)"
      "(\<forall> p. natural p \<longrightarrow> persists p)"
  shows "persists power"
  using assms by blast

lemma the_integrity_objection_requires_the_missing_power_to_be_a_constitutive_part_of_the_whole:
  fixes whole power :: "'e"
    and hasConstitutivePart presentlyContains :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and intact :: "'e \<Rightarrow> bool"
  assumes "hasConstitutivePart whole power"
      "(\<forall> x p. intact x \<longrightarrow> hasConstitutivePart x p \<longrightarrow> presentlyContains x p)"
      "\<not> presentlyContains whole power"
  shows "\<not> intact whole"
  using assms by blast

lemma the_argument_from_cooperation_in_merit_needs_its_reward_rule_to_cover_accidental_principles_as_well_as_constitutive_parts:
  fixes body faculty :: "'e"
    and sharesInMerit sharesInReward :: "'e \<Rightarrow> bool"
  assumes "sharesInMerit body \<and> sharesInMerit faculty"
      "(\<forall> x. sharesInMerit x \<longrightarrow> sharesInReward x)"
  shows "sharesInReward body \<and> sharesInReward faculty"
  using assms by blast

lemma the_identity_objection_transmits_a_loss_from_visual_power_to_eye_and_from_eye_to_person_only_with_both_identity_conditions:
  fixes samePower sameEye samePerson :: "bool"
  assumes "sameEye \<longrightarrow> samePower"
      "samePerson \<longrightarrow> sameEye"
      "\<not> samePower"
  shows "\<not> samePerson"
  using assms by blast

lemma restoration_of_sight_with_a_sound_organ_challenges_an_inference_to_irreversible_weakening_of_its_root:
  fixes elder :: "'e"
    and regainedSight rootPermanentlyWeakened :: "'e \<Rightarrow> bool"
  assumes "regainedSight elder"
      "(\<forall> p. rootPermanentlyWeakened p \<longrightarrow> \<not> regainedSight p)"
  shows "\<not> rootPermanentlyWeakened elder"
  using assms by blast

lemma if_sense_belongs_to_the_composite_its_actual_exercise_cannot_be_inferred_from_persistence_of_the_soul_alone:
  fixes sensation :: "'e"
    and needsFlesh exercisedInSeparation :: "'e \<Rightarrow> bool"
  assumes "needsFlesh sensation"
      "(\<forall> p. needsFlesh p \<longrightarrow> \<not> exercisedInSeparation p)"
  shows "\<not> exercisedInSeparation sensation"
  using assms by blast

lemma the_metaphysics_contrarys_qualified_claim_about_intellect_does_not_entail_survival_of_every_kind_of_power:
  fixes intellect sense :: "'e"
    and mayRemain :: "'e \<Rightarrow> bool"
  assumes "mayRemain intellect \<and> \<not> mayRemain sense"
  shows "((\<exists> p. mayRemain p)) \<and> \<not> ((\<forall> p. mayRemain p))"
  using assms by blast

lemma the_exclusive_separability_reading_excludes_a_nonintellectual_power_from_existing_in_act_apart_from_the_body:
  fixes sensation :: "'e"
    and separates intellectual :: "'e \<Rightarrow> bool"
  assumes "(\<forall> p. separates p \<longrightarrow> intellectual p)"
      "\<not> intellectual sensation"
  shows "\<not> separates sensation"
  using assms by blast

datatype faculty_in_supplement = SightInSupplement | HearingInSupplement | NutritionInSupplement | UnderstandingInSupplement | WillingInSupplement
datatype subject_of_faculty = LivingComposite | IntellectiveSoul
fun proper_subject_of_faculty :: "faculty_in_supplement \<Rightarrow> subject_of_faculty" where
 "proper_subject_of_faculty SightInSupplement = LivingComposite" |
 "proper_subject_of_faculty HearingInSupplement = LivingComposite" |
 "proper_subject_of_faculty NutritionInSupplement = LivingComposite" |
 "proper_subject_of_faculty UnderstandingInSupplement = IntellectiveSoul" |
 "proper_subject_of_faculty WillingInSupplement = IntellectiveSoul"
definition survives_as_actual_faculty :: "faculty_in_supplement \<Rightarrow> bool" where
 "survives_as_actual_faculty f \<longleftrightarrow> proper_subject_of_faculty f = IntellectiveSoul"
lemma the_proper_subject_of_an_operation_distinguishes_actual_persistence_from_persistence_in_its_root:
 "\<not> survives_as_actual_faculty SightInSupplement \<and> \<not> survives_as_actual_faculty HearingInSupplement \<and> \<not> survives_as_actual_faculty NutritionInSupplement \<and> survives_as_actual_faculty UnderstandingInSupplement \<and> survives_as_actual_faculty WillingInSupplement"
 by (simp add: survives_as_actual_faculty_def)
lemma a_strictly_lower_natural_rank_for_each_new_mediating_faculty_cannot_continue_indefinitely:
 fixes rank :: "nat \<Rightarrow> nat"
 shows "\<not> (\<forall>n. rank (Suc n) < rank n)"
proof
 assume descent: "\<forall>n. rank (Suc n) < rank n"
 have bound: "rank n + n \<le> rank 0" for n
 proof (induction n)
   case 0 show ?case by simp
 next
   case (Suc n)
   have "rank (Suc n) < rank n" using descent by blast
   with Suc.IH show ?case by arith
 qed
 from bound[of "Suc (rank 0)"] show False by arith
qed

lemma a_single_inventory_can_include_both_an_actual_intellective_power_and_a_sensory_power_retained_only_radically:
  fixes intellect sense :: "'e"
    and carried actual :: "'e \<Rightarrow> bool"
  assumes "carried intellect \<and> carried sense"
      "actual intellect \<and> \<not> actual sense"
  shows "((\<exists> p. carried p \<and> actual p)) \<and> ((\<exists> p. carried p \<and> \<not> actual p))"
  using assms by blast

lemma an_intellectual_sense_or_a_radically_retained_external_sense_can_both_satisfy_the_quotation_without_actual_external_sensation:
  fixes citedExpression :: "'e"
    and intellectual retainedRadically externalInAct :: "'e \<Rightarrow> bool"
  assumes "intellectual citedExpression \<or> retainedRadically citedExpression"
      "intellectual citedExpression \<longrightarrow> \<not> externalInAct citedExpression"
      "retainedRadically citedExpression \<longrightarrow> \<not> externalInAct citedExpression"
  shows "\<not> externalInAct citedExpression"
  using assms by blast

lemma being_the_origin_of_an_organic_capacity_does_not_make_the_soul_its_proper_subject:
  fixes soul power :: "'e"
    and originates inheresIn :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "originates soul power \<and> \<not> inheresIn power soul"
  shows "\<not> ((\<forall> s p. originates s p \<longrightarrow> inheresIn p s))"
  using assms by blast

lemma loss_of_a_participating_deputy_does_not_abolish_the_power_still_possessed_by_the_king:
  fixes king deputy :: "'e"
    and retainsPower :: "'e \<Rightarrow> bool"
  assumes "retainsPower king \<and> \<not> retainsPower deputy"
  shows "king \<noteq> deputy \<and> retainsPower king"
  using assms by auto

lemma the_body_and_an_accidental_faculty_can_both_cooperate_in_merit_while_only_the_body_is_a_constitutive_part_of_the_person:
  fixes body faculty :: "'e"
    and cooperates constituent :: "'e \<Rightarrow> bool"
  assumes "cooperates body \<and> constituent body"
      "cooperates faculty \<and> \<not> constituent faculty"
  shows "\<not> ((\<forall> x. cooperates x \<longrightarrow> constituent x)) \<and> body \<noteq> faculty"
  using assms by auto

lemma sameness_of_water_across_a_change_of_temperature_is_a_counterexample_to_identifying_a_subject_by_each_operational_accident:
  fixes earlier later :: "'e"
    and water quality :: "'e \<Rightarrow> nat"
  assumes "water earlier = water later"
      "quality earlier \<noteq> quality later"
  shows "\<not> ((\<forall> x y. water x = water y \<longrightarrow> quality x = quality y))"
  using assms by blast

lemma decline_of_the_aged_organ_is_compatible_with_an_undiminished_source_of_its_power:
  fixes body soul :: "'e"
    and weakened :: "'e \<Rightarrow> bool"
  assumes "weakened body \<and> \<not> weakened soul"
  shows "body \<noteq> soul"
  using assms by auto

end
