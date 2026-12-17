theory Aquinas_TertiaRising
  imports Aquinas_TertiaRedemption
begin

lemma bearing_the_common_condition_and_liberating_the_captives_are_distinct_ends_of_descent:
  fixes descent :: "'e"
    and sharesCondition liberatesCaptives manifestsPower :: "'e \<Rightarrow> bool"
  assumes "sharesCondition descent"
      "liberatesCaptives descent"
      "(\<forall> x. liberatesCaptives x \<longrightarrow> manifestsPower x)"
  shows "sharesCondition descent \<and> manifestsPower descent"
  using assms by blast

lemma presence_through_an_effect_does_not_locate_the_soul_in_every_recipient_region:
  fixes soul :: "'e"
    and fathers other :: "'f"
    and presentIn effectsIn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "presentIn soul fathers"
      "effectsIn soul other"
      "\<not> presentIn soul other"
  shows "presentIn soul fathers \<and> \<not> ((\<forall> r. effectsIn soul r \<longrightarrow> presentIn soul r))"
  using assms by blast

lemma the_whole_person_can_be_present_according_to_a_part_without_every_part_being_there:
  fixes christ soul body :: "'e"
    and region :: "'f"
    and partPresent personalPresence :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "partPresent soul region"
      "\<not> partPresent body region"
      "(\<forall> r. partPresent soul r \<longrightarrow> personalPresence christ r)"
  shows "personalPresence christ region \<and> \<not> partPresent body region"
  using assms by blast

lemma a_single_moment_of_reunion_terminates_the_two_separate_intervals:
  fixes reunion :: "'e"
    and soulLeavesUnderworld bodyLeavesTomb :: "'e \<Rightarrow> bool"
  assumes "soulLeavesUnderworld reunion"
      "bodyLeavesTomb reunion"
  shows "(\<exists> t. soulLeavesUnderworld t \<and> bodyLeavesTomb t)"
  using assms by blast

lemma removal_of_the_only_remaining_bar_opens_the_way_for_the_fathers:
  fixes father :: "'e"
    and personalFaultRemitted commonBarRemoved canEnter :: "'e \<Rightarrow> bool"
  assumes "personalFaultRemitted father"
      "commonBarRemoved father"
      "(\<forall> x. personalFaultRemitted x \<longrightarrow> commonBarRemoved x \<longrightarrow> canEnter x)"
  shows "canEnter father"
  using assms by blast

lemma lack_of_union_through_formed_faith_excludes_the_specified_liberating_effect:
  fixes soul :: "'e"
    and unitedByFormedFaith releasedByDescent :: "'e \<Rightarrow> bool"
  assumes "\<not> unitedByFormedFaith soul"
      "(\<forall> x. releasedByDescent x \<longrightarrow> unitedByFormedFaith x)"
  shows "\<not> releasedByDescent soul"
  using assms by blast

lemma the_sources_proposed_absence_of_grace_restricts_the_fruit_of_liberation:
  fixes child :: "'e"
    and hasGrace obtainsEternalLife :: "'e \<Rightarrow> bool"
  assumes "\<not> hasGrace child"
      "(\<forall> x. obtainsEternalLife x \<longrightarrow> hasGrace x)"
  shows "\<not> obtainsEternalLife child"
  using assms by blast

lemma one_enduring_efficacy_gives_the_same_rule_for_comparable_purgatorial_cases:
  fixes earlier later :: "'e"
    and meetsCondition canBeReleased :: "'e \<Rightarrow> bool"
  assumes "meetsCondition earlier"
      "meetsCondition later"
      "(\<forall> x. meetsCondition x \<longrightarrow> canBeReleased x)"
  shows "canBeReleased earlier \<and> canBeReleased later"
  using assms by blast

lemma resurrection_completes_a_work_that_death_alone_does_not_manifest:
  fixes christ :: "'e"
    and deathAttested rises certifiesHope :: "'e \<Rightarrow> bool"
  assumes "deathAttested christ"
      "rises christ"
      "(\<forall> x. deathAttested x \<longrightarrow> rises x \<longrightarrow> certifiesHope x)"
  shows "certifiesHope christ"
  using assms by blast

lemma the_timing_must_allow_both_evidence_of_death_and_prompt_confirmation:
  fixes thirdDay :: "'e"
    and enoughToAttestDeath promptEnoughForFaith fittingTime :: "'e \<Rightarrow> bool"
  assumes "enoughToAttestDeath thirdDay"
      "promptEnoughForFaith thirdDay"
      "(\<forall> x. enoughToAttestDeath x \<longrightarrow> promptEnoughForFaith x \<longrightarrow> fittingTime x)"
  shows "fittingTime thirdDay"
  using assms by blast

lemma an_earlier_return_to_mortal_life_does_not_defeat_priority_in_immortal_resurrection:
  fixes earlier christ :: "'e"
    and returnsToLife diesAgain perfectRising :: "'e \<Rightarrow> bool"
  assumes "returnsToLife earlier"
      "diesAgain earlier"
      "(\<forall> x. perfectRising x \<longrightarrow> \<not> diesAgain x)"
      "perfectRising christ"
  shows "(returnsToLife earlier \<and> \<not> perfectRising earlier) \<and> perfectRising christ"
  using assms by blast

lemma the_divine_power_of_the_same_person_reunites_the_created_soul_and_body:
  fixes christ :: "'e"
    and canReuniteAsGod canReuniteByCreatureAlone risesThroughDivinePower :: "'e \<Rightarrow> bool"
  assumes "canReuniteAsGod christ"
      "\<not> canReuniteByCreatureAlone christ"
      "(\<forall> x. canReuniteAsGod x \<longrightarrow> risesThroughDivinePower x)"
  shows "risesThroughDivinePower christ \<and> \<not> canReuniteByCreatureAlone christ"
  using assms by blast

lemma an_apparent_body_would_fail_the_identity_condition_of_true_resurrection:
  fixes risen :: "'e"
    and genuinelyEmbodied appearsOnly trueResurrection :: "'e \<Rightarrow> bool"
  assumes "trueResurrection risen"
      "(\<forall> x. trueResurrection x \<longrightarrow> genuinelyEmbodied x)"
      "(\<forall> x. appearsOnly x \<longrightarrow> \<not> genuinelyEmbodied x)"
  shows "genuinelyEmbodied risen \<and> \<not> appearsOnly risen"
  using assms by blast

lemma the_unimpeded_glory_of_the_soul_reaches_the_resumed_body:
  fixes christ :: "'e"
    and soulGlorified overflowUnimpeded bodyGlorified :: "'e \<Rightarrow> bool"
  assumes "soulGlorified christ"
      "overflowUnimpeded christ"
      "(\<forall> x. soulGlorified x \<longrightarrow> overflowUnimpeded x \<longrightarrow> bodyGlorified x)"
  shows "bodyGlorified christ"
  using assms by blast

lemma bodily_integrity_requires_the_members_belonging_to_true_human_nature:
  fixes member :: "'e"
    and belongsToIntegrity restored :: "'e \<Rightarrow> bool"
  assumes "belongsToIntegrity member"
      "(\<forall> p. belongsToIntegrity p \<longrightarrow> restored p)"
  shows "restored member"
  using assms by blast

lemma the_presence_of_scars_can_ground_testimony_without_present_injury:
  fixes body :: "'e"
    and retainsScars bearsWitness currentlyWounded :: "'e \<Rightarrow> bool"
  assumes "retainsScars body"
      "(\<forall> x. retainsScars x \<longrightarrow> bearsWitness x)"
      "\<not> currentlyWounded body"
  shows "bearsWitness body \<and> \<not> currentlyWounded body"
  using assms by blast

lemma knowledge_from_chosen_witnesses_can_extend_beyond_their_own_number:
  fixes witness laterBeliever :: "'e"
    and sawRisen believesThroughTestimony :: "'e \<Rightarrow> bool"
  assumes "sawRisen witness"
      "believesThroughTestimony laterBeliever"
      "\<not> sawRisen laterBeliever"
  shows "((\<exists> x. sawRisen x)) \<and> ((\<exists> y. believesThroughTestimony y \<and> \<not> sawRisen y))"
  using assms by blast

lemma an_angelic_announcement_can_precede_a_witness_sight_of_the_risen_body:
  fixes hearer :: "'e"
    and receivesAnnouncement seesTransition receivesEvidenceLater :: "'e \<Rightarrow> bool"
  assumes "receivesAnnouncement hearer"
      "\<not> seesTransition hearer"
      "(\<forall> x. receivesAnnouncement x \<longrightarrow> receivesEvidenceLater x)"
  shows "receivesEvidenceLater hearer \<and> \<not> seesTransition hearer"
  using assms by blast

lemma periodic_appearances_can_attest_bodily_reality_without_suggesting_a_return_to_mortality:
  fixes witness :: "'e"
    and repeatedEncounters continuousResidence knowsBody :: "'e \<Rightarrow> bool"
  assumes "repeatedEncounters witness"
      "\<not> continuousResidence witness"
      "(\<forall> x. repeatedEncounters x \<longrightarrow> knowsBody x)"
  shows "knowsBody witness \<and> \<not> continuousResidence witness"
  using assms by blast

lemma an_appearance_under_an_unrecognized_form_can_address_a_doubting_recipient:
  fixes disciple :: "'e"
    and encounters failsToRecognize faithUnsettled :: "'e \<Rightarrow> bool"
  assumes "encounters disciple"
      "faithUnsettled disciple"
      "(\<forall> x. encounters x \<longrightarrow> faithUnsettled x \<longrightarrow> failsToRecognize x)"
  shows "encounters disciple \<and> failsToRecognize disciple"
  using assms by blast

lemma sensible_evidence_and_deduction_from_natural_principles_are_distinct_kinds_of_proof:
  fixes resurrection :: "'e"
    and hasSensibleEvidence demonstrableByNaturalCauses :: "'e \<Rightarrow> bool"
  assumes "hasSensibleEvidence resurrection"
      "\<not> demonstrableByNaturalCauses resurrection"
  shows "\<not> ((\<forall> x. hasSensibleEvidence x \<longrightarrow> demonstrableByNaturalCauses x))"
  using assms by blast

lemma complementary_signs_can_support_identity_and_a_glorified_condition:
  fixes touch disappearance :: "'e"
    and supportsIdentity supportsGlorification :: "'e \<Rightarrow> bool"
  assumes "supportsIdentity touch"
      "supportsGlorification disappearance"
  shows "((\<exists> x. supportsIdentity x)) \<and> ((\<exists> y. supportsGlorification y))"
  using assms by blast

lemma the_instrument_naturally_united_to_the_word_communicates_life_to_others:
  fixes word christ other :: "'e"
    and givesLifeTo actsThrough :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "givesLifeTo word christ"
      "actsThrough word christ"
      "(\<forall> x y. givesLifeTo x y \<longrightarrow> actsThrough x y \<longrightarrow> givesLifeTo x other)"
  shows "givesLifeTo word other"
  using assms by blast

lemma one_divine_source_can_quicken_body_and_soul_in_distinct_ways:
  fixes body soul :: "'e"
    and givesLifeByGrace givesLifeBySoul :: "'e \<Rightarrow> bool"
  assumes "givesLifeByGrace soul"
      "givesLifeBySoul body"
  shows "((\<exists> x. givesLifeByGrace x)) \<and> ((\<exists> y. givesLifeBySoul y))"
  using assms by blast

end
