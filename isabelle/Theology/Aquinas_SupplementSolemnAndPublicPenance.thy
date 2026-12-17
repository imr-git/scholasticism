theory Aquinas_SupplementSolemnAndPublicPenance
  imports Aquinas_SupplementConditionsOfReceipt
begin

lemma publication_of_a_confessed_fault_by_the_priest_would_be_impermissible_under_the_seal:
  fixes solemnAct :: "'e"
    and priestDisclosesConfession lawful :: "'e \<Rightarrow> bool"
  assumes "priestDisclosesConfession solemnAct"
      "(\<forall> x. priestDisclosesConfession x \<longrightarrow> \<not> lawful x)"
  shows "\<not> lawful solemnAct"
  using assms by blast

lemma secrecy_of_the_judgment_would_entail_secrecy_of_performance_only_if_imposition_and_execution_shared_one_visibility:
  fixes penance :: "'e"
    and privatelyImposed publiclyPerformed :: "'e \<Rightarrow> bool"
  assumes "privatelyImposed penance"
      "(\<forall> x. privatelyImposed x \<longrightarrow> \<not> publiclyPerformed x)"
  shows "\<not> publiclyPerformed penance"
  using assms by blast

lemma restoring_every_form_of_dignity_would_conflict_with_the_remaining_disability_after_solemn_penance:
  fixes person :: "'e"
    and fullyRestoredInGrace eligibleForClericalPromotion :: "'e \<Rightarrow> bool"
  assumes "fullyRestoredInGrace person"
      "\<not> eligibleForClericalPromotion person"
  shows "\<not> ((\<forall> x. fullyRestoredInGrace x \<longrightarrow> eligibleForClericalPromotion x))"
  using assms by blast

lemma the_general_sacramental_rule_applies_to_penance_only_at_the_level_of_some_solemnity:
  fixes penance :: "'e"
    and sacrament :: "'e \<Rightarrow> bool"
    and solemnFormOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "sacrament penance"
      "(\<forall> x. sacrament x \<longrightarrow> (\<exists> rite. solemnFormOf rite x))"
  shows "(\<exists> rite. solemnFormOf rite penance)"
  using assms by blast

lemma a_remedy_addressing_a_public_example_can_also_edify_observers:
  fixes remedy :: "'e"
    and publicExample publicCorrection edifiesOthers :: "'e \<Rightarrow> bool"
  assumes "publicExample remedy"
      "(\<forall> x. publicExample x \<longrightarrow> publicCorrection x)"
      "(\<forall> x. publicCorrection x \<longrightarrow> edifiesOthers x)"
  shows "edifiesOthers remedy"
  using assms by blast

lemma a_person_doing_penance_for_another_refutes_a_certain_inference_from_the_public_act_to_personal_guilt:
  fixes companion :: "'e"
    and offense :: "'f"
    and performsPenanceFor committed :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "performsPenanceFor companion offense"
      "\<not> committed companion offense"
  shows "\<not> ((\<forall> x y. performsPenanceFor x y \<longrightarrow> committed x y))"
  using assms by blast

lemma private_imposition_and_public_execution_of_one_penance_do_not_make_the_two_stages_identical:
  fixes imposition execution :: "'e"
    and penance :: "'f"
    and concerns :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and publiclyVisible :: "'e \<Rightarrow> bool"
  assumes "concerns imposition penance \<and> concerns execution penance"
      "\<not> publiclyVisible imposition"
      "publiclyVisible execution"
  shows "imposition \<noteq> execution \<and> concerns imposition penance \<and> concerns execution penance"
  using assms by metis

lemma restoration_to_grace_is_consistent_with_the_loss_of_a_former_dignity:
  fixes penitent :: "'e"
    and inFormerGrace inFormerDignity :: "'e \<Rightarrow> bool"
  assumes "inFormerGrace penitent"
      "\<not> inFormerDignity penitent"
  shows "\<not> ((\<forall> x. inFormerGrace x \<longleftrightarrow> inFormerDignity x))"
  using assms by blast

lemma absence_of_an_indelible_character_entails_repeatable_solemnity_only_under_an_unrestricted_analogy:
  fixes penance :: "'e"
    and imprintsCharacter repeatableSolemnity :: "'e \<Rightarrow> bool"
  assumes "\<not> imprintsCharacter penance"
      "(\<forall> x. \<not> imprintsCharacter x \<longrightarrow> repeatableSolemnity x)"
  shows "repeatableSolemnity penance"
  using assms by blast

lemma a_new_fault_as_grave_as_the_first_reestablishes_its_gravity_condition_without_settling_repeatability:
  fixes first laterFault :: "'e"
    and gravity :: "'e \<Rightarrow> nat"
    and threshold :: "nat"
  assumes "threshold \<le> gravity first"
      "gravity first \<le> gravity laterFault"
  shows "threshold \<le> gravity laterFault"
  using assms by simp

lemma the_single_expulsion_from_paradise_is_the_exemplar_for_nonrepetition_of_this_solemn_sign:
  fixes rite :: "'e"
    and expulsion :: "'f"
    and signifies :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and occurredOnce :: "'f \<Rightarrow> bool"
    and signUsedOnce :: "'e \<Rightarrow> bool"
  assumes "signifies rite expulsion"
      "occurredOnce expulsion"
      "(\<forall> r e. signifies r e \<longrightarrow> occurredOnce e \<longrightarrow> signUsedOnce r)"
  shows "signUsedOnce rite"
  using assms by blast

lemma repetition_compatible_with_the_signification_of_one_rite_cannot_settle_the_signification_of_every_rite:
  fixes eucharist solemnPenance :: "'e"
    and compatibleWithRepetition :: "'e \<Rightarrow> bool"
  assumes "compatibleWithRepetition eucharist"
      "\<not> compatibleWithRepetition solemnPenance"
  shows "\<not> ((\<forall> x y. compatibleWithRepetition x \<longrightarrow> compatibleWithRepetition y))"
  using assms by blast

lemma a_new_need_for_penance_can_coexist_with_the_nonrepeatability_of_the_earlier_profession:
  fixes person :: "'e"
    and owesFurtherPenance mayRepeatSolemnity :: "'e \<Rightarrow> bool"
  assumes "owesFurtherPenance person"
      "\<not> mayRepeatSolemnity person"
  shows "\<not> ((\<forall> x. owesFurtherPenance x \<longrightarrow> mayRepeatSolemnity x))"
  using assms by blast

lemma a_ritual_custom_for_men_would_exclude_women_only_if_it_were_required_uniformly_for_every_participant:
  fixes candidate :: "'e"
    and mayUndergoRite mayFollowHairCustom :: "'e \<Rightarrow> bool"
  assumes "\<not> mayFollowHairCustom candidate"
      "(\<forall> x. mayUndergoRite x \<longrightarrow> mayFollowHairCustom x)"
  shows "\<not> mayUndergoRite candidate"
  using assms by blast

lemma a_graver_fault_would_imply_the_same_solemn_assignment_only_if_gravity_alone_fixed_the_rite:
  fixes lay cleric :: "'e"
    and gravity :: "'e \<Rightarrow> nat"
    and receivesSolemnPenance :: "'e \<Rightarrow> bool"
  assumes "gravity lay < gravity cleric"
      "receivesSolemnPenance lay"
      "(\<forall> x y. gravity x < gravity y \<longrightarrow> receivesSolemnPenance x \<longrightarrow> receivesSolemnPenance y)"
  shows "receivesSolemnPenance cleric"
  using assms by blast

lemma a_power_to_absolve_in_conscience_implies_power_to_impose_the_solemn_rite_only_under_an_office_equivalence:
  fixes priest :: "'e"
    and mayAbsolveInConscience mayImposeSolemn :: "'e \<Rightarrow> bool"
  assumes "mayAbsolveInConscience priest"
      "(\<forall> x. mayAbsolveInConscience x \<longrightarrow> mayImposeSolemn x)"
  shows "mayImposeSolemn priest"
  using assms by blast

lemma the_same_penitential_rite_can_be_undergone_with_different_observances:
  fixes man woman :: "'e"
    and undergoes takesMaleHairObservance :: "'e \<Rightarrow> bool"
  assumes "undergoes man \<and> undergoes woman"
      "takesMaleHairObservance man \<and> \<not> takesMaleHairObservance woman"
  shows "\<not> ((\<forall> x. undergoes x \<longrightarrow> takesMaleHairObservance x)) \<and> undergoes man"
  using assms by blast

lemma increased_personal_culpability_can_coexist_with_a_reason_to_withhold_that_public_solemnity:
  fixes cleric lay :: "'e"
    and gravity :: "'e \<Rightarrow> nat"
    and receivesRite :: "'e \<Rightarrow> bool"
  assumes "gravity lay < gravity cleric"
      "receivesRite lay"
      "\<not> receivesRite cleric"
  shows "\<not> ((\<forall> x y. gravity x < gravity y \<longrightarrow> receivesRite x \<longrightarrow> receivesRite y))"
  using assms by blast

lemma a_solemn_measure_reserved_for_the_gravest_cases_requires_the_office_assigned_to_that_level_of_care:
  fixes minister :: "'e"
    and solemnMeasure :: "'f"
    and reservedForGreatest :: "'f \<Rightarrow> bool"
    and mayImpose :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and bishop :: "'e \<Rightarrow> bool"
  assumes "reservedForGreatest solemnMeasure"
      "(\<forall> x r. reservedForGreatest r \<longrightarrow> mayImpose x r \<longrightarrow> bishop x)"
  shows "mayImpose minister solemnMeasure \<longrightarrow> bishop minister"
  using assms by blast

end
