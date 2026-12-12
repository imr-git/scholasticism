theory Aquinas_SupplementResurrection
  imports Aquinas_SupplementSeparatedSouls
begin

lemma a_sign_of_judgment_does_not_by_itself_date_the_event:
  fixes portent :: "'e"
    and marksComing determinesDate :: "'e \<Rightarrow> bool"
  assumes "marksComing portent"
      "\<not> determinesDate portent"
  shows "\<not> ((\<forall> x. marksComing x \<longrightarrow> determinesDate x))"
  using assms by blast

lemma prior_obscuration_and_later_radiance_need_not_conflict:
  fixes earlier later :: "'e"
    and dark radiant :: "'e \<Rightarrow> bool"
  assumes "dark earlier"
      "radiant later"
      "(\<forall> t. radiant t \<longrightarrow> \<not> dark t)"
  shows "dark earlier \<and> \<not> dark later"
  using assms by blast

lemma cessation_of_an_office_can_explain_the_shaking_of_powers:
  fixes angel :: "'e"
    and formerOfficeCeases changeInEffect disappears :: "'e \<Rightarrow> bool"
  assumes "formerOfficeCeases angel"
      "(\<forall> x. formerOfficeCeases x \<longrightarrow> changeInEffect x)"
      "\<not> disappears angel"
  shows "changeInEffect angel \<and> \<not> disappears angel"
  using assms by blast

lemma a_world_ordered_to_glorified_humanity_requires_a_fitting_disposition:
  fixes world :: "'e"
    and ordainedToRenewal bearsContraryDispositions needsPurification :: "'e \<Rightarrow> bool"
  assumes "ordainedToRenewal world"
      "bearsContraryDispositions world"
      "(\<forall> x. ordainedToRenewal x \<longrightarrow> bearsContraryDispositions x \<longrightarrow> needsPurification x)"
  shows "needsPurification world"
  using assms by blast

lemma the_choice_of_fire_rest_on_two_distinct_claims_about_its_fitness:
  fixes fire :: "'e"
    and comparativelyUnaffected effectiveAtSeparating suitableInstrument :: "'e \<Rightarrow> bool"
  assumes "comparativelyUnaffected fire"
      "effectiveAtSeparating fire"
      "(\<forall> x. comparativelyUnaffected x \<longrightarrow> effectiveAtSeparating x \<longrightarrow> suitableInstrument x)"
  shows "suitableInstrument fire"
  using assms by blast

lemma a_distinct_instrumental_use_does_not_require_a_distinct_species_of_fire:
  fixes ordinary finalFire :: "'e"
    and kind :: "'e \<Rightarrow> 'e"
    and commonNature :: "'e"
    and finalOffice :: "'e \<Rightarrow> bool"
  assumes "kind ordinary = commonNature"
      "kind finalFire = commonNature"
      "finalOffice finalFire"
  shows "kind finalFire = kind ordinary \<and> finalOffice finalFire"
  using assms by metis

lemma stopping_heavenly_motion_and_elemental_purification_are_different:
  fixes heaven :: "'e"
    and hasElementalContrary cleansedByFire motionCeases :: "'e \<Rightarrow> bool"
  assumes "\<not> hasElementalContrary heaven"
      "(\<forall> x. cleansedByFire x \<longrightarrow> hasElementalContrary x)"
      "motionCeases heaven"
  shows "motionCeases heaven \<and> \<not> cleansedByFire heaven"
  using assms by blast

lemma an_element_can_remain_after_a_corruptive_disposition_is_removed:
  fixes element :: "'e"
    and retainsNature hasAdventitiousDisposition remains :: "'e \<Rightarrow> bool"
  assumes "retainsNature element"
      "\<not> hasAdventitiousDisposition element"
      "(\<forall> x. retainsNature x \<longrightarrow> remains x)"
  shows "remains element \<and> \<not> hasAdventitiousDisposition element"
  using assms by blast

lemma a_purification_directed_to_human_habitation_has_a_limited_scope:
  fixes region :: "'e"
    and affectedByHumanUse withinPurification :: "'e \<Rightarrow> bool"
  assumes "\<not> affectedByHumanUse region"
      "(\<forall> x. withinPurification x \<longrightarrow> affectedByHumanUse x)"
  shows "\<not> withinPurification region"
  using assms by blast

lemma a_single_conflagration_can_have_effects_on_both_sides_of_judgment:
  fixes preliminary subsequent :: "'e"
    and occursBeforeJudgment occursAfterJudgment belongsToConflagration :: "'e \<Rightarrow> bool"
  assumes "belongsToConflagration preliminary \<and> occursBeforeJudgment preliminary"
      "belongsToConflagration subsequent \<and> occursAfterJudgment subsequent"
  shows "((\<exists> x. belongsToConflagration x \<and> occursBeforeJudgment x)) \<and> ((\<exists> x. belongsToConflagration x \<and> occursAfterJudgment x))"
  using assms by blast

lemma impassibility_limits_the_later_punitive_action:
  fixes blessed :: "'e"
    and impassible suffersFire :: "'e \<Rightarrow> bool"
  assumes "impassible blessed"
      "(\<forall> x. suffersFire x \<longrightarrow> \<not> impassible x)"
  shows "\<not> suffersFire blessed"
  using assms by blast

lemma the_interpretation_distributes_different_aspects_of_fire_to_different_ends:
  fixes brightness burning :: "'e"
    and servesGlory servesPunishment :: "'e \<Rightarrow> bool"
  assumes "servesGlory brightness"
      "servesPunishment burning"
  shows "((\<exists> x. servesGlory x)) \<and> ((\<exists> x. servesPunishment x))"
  using assms by blast

lemma the_final_good_of_the_whole_person_requires_an_embodied_subject:
  fixes human :: "'e"
    and reachesFinalGood embodiedAtFulfillment willRise :: "'e \<Rightarrow> bool"
  assumes "reachesFinalGood human"
      "(\<forall> x. reachesFinalGood x \<longrightarrow> embodiedAtFulfillment x)"
      "(\<forall> x. embodiedAtFulfillment x \<longrightarrow> willRise x)"
  shows "willRise human"
  using assms by blast

lemma a_species_wide_need_for_embodiment_gives_a_universal_conclusion:
  fixes humanSoul foreverSeparate finalStateFitting :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. humanSoul x \<longrightarrow> finalStateFitting x)"
      "(\<forall> x. humanSoul x \<longrightarrow> foreverSeparate x \<longrightarrow> \<not> finalStateFitting x)"
  shows "(\<forall> x. humanSoul x \<longrightarrow> \<not> foreverSeparate x)"
  using assms by blast

lemma an_inclination_toward_union_need_not_supply_an_active_principle_of_resurrection:
  fixes resurrection :: "'e"
    and naturalInclination naturalActivePrinciple naturalWithoutQualification :: "'e \<Rightarrow> bool"
  assumes "naturalInclination resurrection"
      "\<not> naturalActivePrinciple resurrection"
      "(\<forall> x. naturalWithoutQualification x \<longrightarrow> naturalActivePrinciple x)"
  shows "naturalInclination resurrection \<and> \<not> naturalWithoutQualification resurrection"
  using assms by blast

lemma christian_mediation_connects_the_principal_and_instrumental_causes:
  fixes divine christ ourRising :: "'e"
    and actsThrough instrumentalFor :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "actsThrough divine christ"
      "instrumentalFor christ ourRising"
  shows "(\<exists> mediator. actsThrough divine mediator \<and> instrumentalFor mediator ourRising)"
  using assms by blast

lemma the_image_of_the_trumpet_brings_together_a_call_and_an_assembly:
  fixes summons :: "'e"
    and signalsGathering directsToJudgment trumpetImage :: "'e \<Rightarrow> bool"
  assumes "signalsGathering summons"
      "directsToJudgment summons"
      "(\<forall> x. signalsGathering x \<longrightarrow> directsToJudgment x \<longrightarrow> trumpetImage x)"
  shows "trumpetImage summons"
  using assms by blast

lemma preparation_of_matter_and_the_restoration_of_life_have_different_agents:
  fixes angel god :: "'e"
    and gathersMatter givesLife :: "'e \<Rightarrow> bool"
  assumes "gathersMatter angel"
      "\<not> givesLife angel"
      "givesLife god"
  shows "((\<exists> x. gathersMatter x \<and> \<not> givesLife x)) \<and> ((\<exists> x. givesLife x))"
  using assms by blast

lemma a_cosmic_cycle_cannot_by_itself_fix_the_time_of_supernatural_resurrection:
  fixes rising :: "'e"
    and causedByHeaven periodicByHeaven :: "'e \<Rightarrow> bool"
  assumes "\<not> causedByHeaven rising"
      "(\<forall> x. periodicByHeaven x \<longrightarrow> causedByHeaven x)"
  shows "\<not> periodicByHeaven rising"
  using assms by blast

lemma a_hidden_terminal_time_cannot_be_computed_from_a_known_beginning_alone:
  fixes beginning ending :: "'e"
    and knownDate :: "'e \<Rightarrow> bool"
  assumes "knownDate beginning"
      "\<not> knownDate ending"
  shows "\<not> ((\<forall> x y. knownDate x \<longrightarrow> knownDate y))"
  using assms by blast

lemma a_conjectured_hour_does_not_supply_a_certain_hour:
  fixes hour :: "'e"
    and conjectured established :: "'e \<Rightarrow> bool"
  assumes "conjectured hour"
      "\<not> established hour"
  shows "\<not> ((\<forall> x. conjectured x \<longrightarrow> established x))"
  using assms by blast

lemma a_successive_preparation_can_terminate_in_an_instantaneous_completion:
  fixes gathering vivification :: "'e"
    and successive instantaneous endsIn :: "'e \<Rightarrow> bool"
  assumes "successive gathering"
      "instantaneous vivification"
      "endsIn vivification"
  shows "((\<exists> x. successive x)) \<and> ((\<exists> y. instantaneous y \<and> endsIn y))"
  using assms by blast

lemma leaving_the_present_form_of_life_applies_to_those_alive_at_the_end:
  fixes survivor :: "'e"
    and nowInMortalLife hasFutureLife crossesDeath :: "'e \<Rightarrow> bool"
  assumes "nowInMortalLife survivor"
      "hasFutureLife survivor"
      "(\<forall> x. nowInMortalLife x \<longrightarrow> hasFutureLife x \<longrightarrow> crossesDeath x)"
  shows "crossesDeath survivor"
  using assms by blast

lemma the_renewed_body_presupposes_a_resolution_of_the_old_mixture_in_this_account:
  fixes body :: "'e"
    and oldMixture heavenlyMotionCeased resolves :: "'e \<Rightarrow> bool"
  assumes "oldMixture body"
      "heavenlyMotionCeased body"
      "(\<forall> x. oldMixture x \<longrightarrow> heavenlyMotionCeased x \<longrightarrow> resolves x)"
  shows "resolves body"
  using assms by blast

lemma divine_appointment_can_determine_reunion_without_a_special_natural_power_in_ashes:
  fixes ashes :: "'e"
    and appointedForReunion possessesSeminalForce :: "'e \<Rightarrow> bool"
  assumes "appointedForReunion ashes"
      "\<not> possessesSeminalForce ashes"
  shows "\<not> ((\<forall> x. appointedForReunion x \<longrightarrow> possessesSeminalForce x))"
  using assms by blast

lemma rising_again_requires_the_return_of_the_body_that_fell:
  fixes fallen raised :: "'e"
    and countsAsResurrection :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. countsAsResurrection x \<longrightarrow> x = fallen)"
      "countsAsResurrection raised"
  shows "raised = fallen"
  using assms by blast

lemma the_one_who_receives_the_final_good_must_be_the_one_whose_end_it_is:
  fixes living restored :: "'e"
    and reachesEndOf :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "reachesEndOf restored living"
      "(\<forall> x y. reachesEndOf x y \<longrightarrow> x = y)"
  shows "restored = living"
  using assms by blast

lemma personal_identity_and_the_actual_arrangement_of_parts_are_distinct_questions:
  fixes rearranged :: "'e"
    and samePerson sameAccidentalArrangement :: "'e \<Rightarrow> bool"
  assumes "samePerson rearranged"
      "\<not> sameAccidentalArrangement rearranged"
  shows "\<not> ((\<forall> x. samePerson x \<longrightarrow> sameAccidentalArrangement x))"
  using assms by blast

end
