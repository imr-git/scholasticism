theory Aquinas_SupplementJudgment
  imports Aquinas_SupplementGlorifiedBody
begin

lemma a_conscientious_witness_requires_the_relevant_deed_to_be_available_to_memory:
  fixes person :: "'e"
    and deed :: "'f"
    and triedFor conscienceWitness remembers :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "triedFor person deed"
      "(\<forall> x y. triedFor x y \<longrightarrow> conscienceWitness x y)"
      "(\<forall> x y. conscienceWitness x y \<longrightarrow> remembers x y)"
  shows "remembers person deed"
  using assms by blast

lemma manifesting_a_conversion_can_require_manifesting_its_antecedent_fault:
  fixes caseOfRepentance :: "'e"
    and repentanceFullyKnown antecedentFaultKnown publicMercyManifest :: "'e \<Rightarrow> bool"
  assumes "publicMercyManifest caseOfRepentance"
      "(\<forall> x. publicMercyManifest x \<longrightarrow> repentanceFullyKnown x)"
      "(\<forall> x. repentanceFullyKnown x \<longrightarrow> antecedentFaultKnown x)"
  shows "antecedentFaultKnown caseOfRepentance"
  using assms by blast

lemma knowledge_of_every_deed_does_not_logically_require_one_shared_instant:
  fixes first second :: "'e"
    and timeOfReview :: "'e \<Rightarrow> 'f"
    and reviewed :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. reviewed x)"
      "timeOfReview first \<noteq> timeOfReview second"
  shows "((\<forall> x. reviewed x)) \<and> \<not> ((\<forall> x y. timeOfReview x = timeOfReview y))"
  using assms by blast

lemma a_particular_judgment_and_a_universal_judgment_have_different_objects:
  fixes individual whole :: "'e"
    and particularEnd finalCommonOrder objectOfJudgment :: "'e \<Rightarrow> bool"
  assumes "particularEnd individual"
      "finalCommonOrder whole"
      "(\<forall> x. particularEnd x \<or> finalCommonOrder x \<longrightarrow> objectOfJudgment x)"
  shows "objectOfJudgment individual \<and> objectOfJudgment whole"
  using assms by blast

lemma a_mentally_conveyed_sentence_need_not_consume_the_time_of_vocal_reading:
  fixes sentence :: "'e"
    and conveyedMentally requiresVocalReading :: "'e \<Rightarrow> bool"
  assumes "conveyedMentally sentence"
      "(\<forall> x. conveyedMentally x \<longrightarrow> \<not> requiresVocalReading x)"
  shows "\<not> requiresVocalReading sentence"
  using assms by blast

lemma a_moment_reserved_to_divine_power_need_not_be_knowable_from_natural_causes:
  fixes event :: "'e"
    and reservedToDivinePower fixedByCreatedCause naturallyPredictable :: "'e \<Rightarrow> bool"
  assumes "reservedToDivinePower event"
      "(\<forall> x. reservedToDivinePower x \<longrightarrow> \<not> fixedByCreatedCause x)"
      "(\<forall> x. naturallyPredictable x \<longrightarrow> fixedByCreatedCause x)"
  shows "\<not> naturallyPredictable event"
  using assms by blast

lemma a_probable_location_is_distinct_from_a_certain_location:
  fixes mount :: "'e"
    and textuallySuggested certainlyEstablished :: "'e \<Rightarrow> bool"
  assumes "textuallySuggested mount"
      "\<not> certainlyEstablished mount"
  shows "\<not> ((\<forall> x. textuallySuggested x \<longrightarrow> certainlyEstablished x))"
  using assms by blast

lemma approval_of_a_sentence_can_be_attributed_without_principal_authority:
  fixes assessor :: "'e"
    and approves joinsJudgment principalJudge :: "'e \<Rightarrow> bool"
  assumes "approves assessor"
      "(\<forall> x. approves x \<longrightarrow> joinsJudgment x)"
      "\<not> principalJudge assessor"
  shows "joinsJudgment assessor \<and> \<not> principalJudge assessor"
  using assms by blast

lemma poverty_without_discipleship_does_not_meet_the_stated_promise:
  fixes poorPerson :: "'e"
    and poor followsChrist promisedSeat :: "'e \<Rightarrow> bool"
  assumes "poor poorPerson"
      "\<not> followsChrist poorPerson"
      "(\<forall> x. promisedSeat x \<longrightarrow> followsChrist x)"
  shows "poor poorPerson \<and> \<not> promisedSeat poorPerson"
  using assms by blast

lemma angelic_approval_is_distinct_from_the_human_office_of_visible_assessor:
  fixes angel :: "'e"
    and visibleHumanForm assessor approves :: "'e \<Rightarrow> bool"
  assumes "\<not> visibleHumanForm angel"
      "(\<forall> x. assessor x \<longrightarrow> visibleHumanForm x)"
      "approves angel"
  shows "approves angel \<and> \<not> assessor angel"
  using assms by blast

lemma the_office_of_punishing_would_not_entail_immunity_from_penalty:
  fixes demon :: "'e"
    and administersPenalty suffersPenalty :: "'e \<Rightarrow> bool"
  assumes "administersPenalty demon"
      "suffersPenalty demon"
  shows "\<not> ((\<forall> x. administersPenalty x \<longrightarrow> \<not> suffersPenalty x))"
  using assms by blast

lemma a_universal_manifestation_includes_witnesses_who_did_not_believe:
  fixes unbeliever :: "'e"
    and human believes seesExaltation :: "'e \<Rightarrow> bool"
  assumes "human unbeliever"
      "\<not> believes unbeliever"
      "(\<forall> x. human x \<longrightarrow> seesExaltation x)"
  shows "seesExaltation unbeliever \<and> \<not> believes unbeliever"
  using assms by blast

lemma a_discussion_of_mixed_deeds_can_end_in_salvation:
  fixes faithful :: "'e"
    and mixedRecord examination receivesSalvation :: "'e \<Rightarrow> bool"
  assumes "mixedRecord faithful"
      "(\<forall> x. mixedRecord x \<longrightarrow> examination x)"
      "receivesSalvation faithful"
  shows "examination faithful \<and> receivesSalvation faithful"
  using assms by blast

lemma a_sentence_of_retribution_and_a_discussion_of_merits_are_distinct:
  fixes caseOfSentence :: "'e"
    and receivesSentence meritsDiscussed :: "'e \<Rightarrow> bool"
  assumes "receivesSentence caseOfSentence"
      "\<not> meritsDiscussed caseOfSentence"
  shows "\<not> ((\<forall> x. receivesSentence x \<longrightarrow> meritsDiscussed x))"
  using assms by blast

lemma an_angelic_relation_to_human_deeds_gives_only_indirect_relevance:
  fixes angel :: "'e"
    and associatedWithHumanAction indirectlyConcerned examinedPersonally :: "'e \<Rightarrow> bool"
  assumes "associatedWithHumanAction angel"
      "(\<forall> x. associatedWithHumanAction x \<longrightarrow> indirectlyConcerned x)"
      "\<not> examinedPersonally angel"
  shows "indirectlyConcerned angel \<and> \<not> examinedPersonally angel"
  using assms by blast

lemma the_domain_of_judicial_authority_follows_the_grant_of_dominion:
  fixes christ creature :: "'e"
    and hasDominion judges :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "hasDominion christ creature"
      "(\<forall> x y. hasDominion x y \<longrightarrow> judges x y)"
  shows "judges christ creature"
  using assms by blast

lemma the_two_advents_have_distinct_visible_conditions:
  fixes first second :: "'e"
    and mediatesBySuffering executesJustice humbled glorified :: "'e \<Rightarrow> bool"
  assumes "mediatesBySuffering first"
      "executesJustice second"
      "(\<forall> x. mediatesBySuffering x \<longrightarrow> humbled x)"
      "(\<forall> x. executesJustice x \<longrightarrow> glorified x)"
  shows "humbled first \<and> glorified second"
  using assms by blast

lemma absence_of_joy_excludes_a_vision_of_goodness_itself_under_this_principle:
  fixes observer :: "'e"
    and seesDivineEssence rejoices :: "'e \<Rightarrow> bool"
  assumes "\<not> rejoices observer"
      "(\<forall> x. seesDivineEssence x \<longrightarrow> rejoices x)"
  shows "\<not> seesDivineEssence observer"
  using assms by blast

lemma renewal_can_add_glory_without_changing_a_things_species:
  fixes worldBefore worldAfter :: "'e"
    and kind :: "'e \<Rightarrow> 'f"
    and renewed :: "'e \<Rightarrow> bool"
  assumes "kind worldBefore = kind worldAfter"
      "renewed worldAfter"
  shows "renewed worldAfter \<and> kind worldAfter = kind worldBefore"
  using assms by metis

lemma the_cessation_of_a_service_can_remove_the_reason_for_heavenly_motion:
  fixes cosmos :: "'e"
    and requiresGeneration requiresHeavenlyMotion :: "'e \<Rightarrow> bool"
  assumes "\<not> requiresGeneration cosmos"
      "(\<forall> x. requiresHeavenlyMotion x \<longrightarrow> requiresGeneration x)"
  shows "\<not> requiresHeavenlyMotion cosmos"
  using assms by blast

lemma knowing_the_kind_of_improvement_does_not_fix_its_measure:
  fixes renewal :: "'e"
    and increasedBrightness measureRevealed :: "'e \<Rightarrow> bool"
  assumes "increasedBrightness renewal"
      "\<not> measureRevealed renewal"
  shows "\<not> ((\<forall> x. increasedBrightness x \<longrightarrow> measureRevealed x))"
  using assms by blast

lemma a_shared_illumination_can_have_different_modes_of_reception:
  fixes earth water :: "'e"
    and modeOf :: "'e \<Rightarrow> 'f"
    and illumined :: "'e \<Rightarrow> bool"
  assumes "illumined earth"
      "illumined water"
      "modeOf earth \<noteq> modeOf water"
  shows "illumined earth \<and> illumined water \<and> modeOf earth \<noteq> modeOf water"
  using assms by blast

lemma excluding_what_lacks_an_order_to_incorruption_depends_on_a_selection_rule:
  fixes mixedBody :: "'e"
    and orderedToIncorruption remainsInRenewedWorld :: "'e \<Rightarrow> bool"
  assumes "\<not> orderedToIncorruption mixedBody"
      "(\<forall> x. remainsInRenewedWorld x \<longrightarrow> orderedToIncorruption x)"
  shows "\<not> remainsInRenewedWorld mixedBody"
  using assms by blast

lemma a_created_likeness_cannot_substitute_for_knowledge_of_the_divine_essence_as_such:
  fixes intellect :: "'e"
    and reliesOnlyOnCreatedLikeness seesEssence receivesEssenceAsIntelligibleForm :: "'e \<Rightarrow> bool"
  assumes "seesEssence intellect"
      "(\<forall> x. seesEssence x \<longrightarrow> receivesEssenceAsIntelligibleForm x)"
      "(\<forall> x. receivesEssenceAsIntelligibleForm x \<longrightarrow> \<not> reliesOnlyOnCreatedLikeness x)"
  shows "\<not> reliesOnlyOnCreatedLikeness intellect"
  using assms by blast

lemma bodily_vision_of_an_effect_can_mediate_recognition_without_seeing_essence:
  fixes witness :: "'e"
    and seesVisibleEffect recognizesDivineGovernance seesEssenceWithEyes :: "'e \<Rightarrow> bool"
  assumes "seesVisibleEffect witness"
      "(\<forall> x. seesVisibleEffect x \<longrightarrow> recognizesDivineGovernance x)"
      "\<not> seesEssenceWithEyes witness"
  shows "recognizesDivineGovernance witness \<and> \<not> seesEssenceWithEyes witness"
  using assms by blast

lemma the_vision_of_essence_does_not_exhaust_divine_power_for_a_creature:
  fixes blessed :: "'e"
    and seesGod comprehendsDivinePower knowsEveryPossible :: "'e \<Rightarrow> bool"
  assumes "seesGod blessed"
      "\<not> comprehendsDivinePower blessed"
      "(\<forall> x. knowsEveryPossible x \<longrightarrow> comprehendsDivinePower x)"
  shows "seesGod blessed \<and> \<not> knowsEveryPossible blessed"
  using assms by blast

lemma bodily_glory_adds_an_object_of_joy_to_the_souls_own_good:
  fixes soul body :: "'e"
    and rejoicesIn :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "rejoicesIn soul soul"
      "rejoicesIn soul body"
      "body \<noteq> soul"
  shows "(\<exists> x. x \<noteq> soul \<and> rejoicesIn soul x \<and> rejoicesIn soul soul)"
  using assms by blast

lemma different_degrees_of_attainment_can_have_one_common_end:
  fixes first second :: "'e"
    and endOf :: "'e \<Rightarrow> 'f"
    and degree :: "'e \<Rightarrow> nat"
  assumes "endOf first = endOf second"
      "degree first < degree second"
  shows "endOf first = endOf second \<and> degree first \<noteq> degree second"
  using assms by auto

lemma charity_orders_merit_to_the_good_enjoyed_in_glory:
  fixes pilgrim :: "'e"
    and hasCharity meritsEnd attainsMansion :: "'e \<Rightarrow> bool"
  assumes "hasCharity pilgrim"
      "(\<forall> x. hasCharity x \<longrightarrow> meritsEnd x)"
      "(\<forall> x. meritsEnd x \<longrightarrow> attainsMansion x)"
  shows "attainsMansion pilgrim"
  using assms by blast

end
