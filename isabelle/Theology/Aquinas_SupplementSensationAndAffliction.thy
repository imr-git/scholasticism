theory Aquinas_SupplementSensationAndAffliction
  imports Aquinas_SupplementSubjectAndPower
begin

lemma being_affected_through_an_earlier_sensory_act_need_not_make_the_present_affection_an_act_of_that_sense:
  fixes later :: "'e"
    and consequentOnPastSensation elicitedBySenseNow :: "'e \<Rightarrow> bool"
  assumes "consequentOnPastSensation later \<and> \<not> elicitedBySenseNow later"
  shows "\<not> ((\<forall> a. consequentOnPastSensation a \<longrightarrow> elicitedBySenseNow a))"
  using assms by blast

lemma the_absence_of_external_stimulation_at_an_act_of_fear_does_not_establish_absence_of_all_bodily_change:
  fixes fear :: "'e"
    and externalStimulus bodilyMotion :: "'e \<Rightarrow> bool"
  assumes "\<not> externalStimulus fear \<and> bodilyMotion fear"
  shows "\<not> ((\<forall> x. \<not> externalStimulus x \<longrightarrow> \<not> bodilyMotion x))"
  using assms by blast

lemma an_image_seen_in_sleep_is_a_counterpart_for_separated_knowledge_only_if_the_analogy_preserves_its_mode_of_cognition:
  fixes dream separate :: "'e"
    and likenessPresent usesOrganicImagination :: "'e \<Rightarrow> bool"
  assumes "likenessPresent dream \<and> likenessPresent separate"
      "usesOrganicImagination dream \<and> \<not> usesOrganicImagination separate"
  shows "(\<not> ((\<forall> x. likenessPresent x \<longrightarrow> usesOrganicImagination x))) \<and> dream \<noteq> separate"
  using assms by auto

lemma the_command_to_remember_does_not_settle_which_kind_of_memory_accounts_for_it:
  fixes richMan :: "'e"
    and remembers usesSenseMemory :: "'e \<Rightarrow> bool"
  assumes "remembers richMan \<and> \<not> usesSenseMemory richMan"
  shows "\<not> ((\<forall> p. remembers p \<longrightarrow> usesSenseMemory p))"
  using assms by blast

lemma the_language_of_joy_and_grief_can_apply_without_the_organic_motion_of_the_sensory_appetite:
  fixes separated :: "'e"
    and rejoices hasOrganicPassion :: "'e \<Rightarrow> bool"
  assumes "rejoices separated \<and> \<not> hasOrganicPassion separated"
  shows "\<not> ((\<forall> s. rejoices s \<longrightarrow> hasOrganicPassion s))"
  using assms by blast

lemma the_need_for_a_bodily_organ_rules_out_actual_exercise_of_a_sensory_operation_in_complete_separation:
  fixes separated :: "'e"
    and canSense hasOrgan :: "'e \<Rightarrow> bool"
  assumes "(\<forall> s. canSense s \<longrightarrow> hasOrgan s)"
      "\<not> hasOrgan separated"
  shows "\<not> canSense separated"
  using assms by blast

lemma aristotles_exclusion_of_recollection_and_love_supports_a_broader_exclusion_only_in_their_sensory_sense:
  fixes recollection love :: "'e"
    and sensory exercisedApart :: "'e \<Rightarrow> bool"
  assumes "sensory recollection \<and> sensory love"
      "(\<forall> a. sensory a \<longrightarrow> \<not> exercisedApart a)"
  shows "\<not> exercisedApart recollection \<and> \<not> exercisedApart love"
  using assms by blast

lemma the_subject_criterion_from_the_previous_article_rules_out_separated_sight_and_hearing_under_an_act_requires_power_rule:
 assumes "\<forall>f. exercised f \<longrightarrow> survives_as_actual_faculty f"
 shows "\<not> exercised SightInSupplement \<and> \<not> exercised HearingInSupplement"
 using assms the_proper_subject_of_an_operation_distinguishes_actual_persistence_from_persistence_in_its_root by blast

lemma a_past_sensory_act_can_ground_a_present_affection_when_no_current_sensory_act_elicits_it:
  fixes past now :: "'e"
    and bodilySensoryAct elicitedBySense :: "'e \<Rightarrow> bool"
    and grounds :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "bodilySensoryAct past \<and> grounds past now"
      "\<not> elicitedBySense now"
  shows "(\<exists> cause. bodilySensoryAct cause \<and> grounds cause now \<and> \<not> elicitedBySense now)"
  using assms by blast

lemma an_act_ascribed_to_the_soul_as_principle_can_still_have_the_composite_as_its_actual_subject:
  fixes fear :: "'e"
    and ascribedToSoul requiresComposite :: "'e \<Rightarrow> bool"
  assumes "ascribedToSoul fear \<and> requiresComposite fear"
  shows "\<not> ((\<forall> a. ascribedToSoul a \<longrightarrow> \<not> requiresComposite a))"
  using assms by blast

lemma a_sleeping_persons_use_of_an_organ_prevents_direct_transfer_of_imaginative_vision_to_a_separated_soul:
  fixes sleeper separated :: "'e"
    and represents requiresOrganOfImagination :: "'e \<Rightarrow> bool"
  assumes "represents sleeper \<and> requiresOrganOfImagination sleeper"
      "represents separated \<and> \<not> requiresOrganOfImagination separated"
  shows "\<not> ((\<forall> x. represents x \<longrightarrow> requiresOrganOfImagination x)) \<and> sleeper \<noteq> separated"
  using assms by auto

lemma an_intellectual_memory_extending_to_present_things_cannot_be_identified_with_sensory_memory_of_the_past_as_past:
  fixes present :: "'e"
    and intellectuallyRetained pastAsPast :: "'e \<Rightarrow> bool"
  assumes "intellectuallyRetained present \<and> \<not> pastAsPast present"
  shows "\<not> ((\<forall> x. intellectuallyRetained x \<longrightarrow> pastAsPast x))"
  using assms by blast

lemma an_act_of_will_can_ground_joy_without_the_motion_of_the_heart_required_for_a_sensory_passion:
  fixes act :: "'e"
    and willingJoy movedHeart sensoryPassion :: "'e \<Rightarrow> bool"
  assumes "willingJoy act \<and> \<not> movedHeart act"
      "(\<forall> a. sensoryPassion a \<longrightarrow> movedHeart a)"
  shows "willingJoy act \<and> \<not> sensoryPassion act"
  using assms by blast

lemma restricting_the_immediate_object_of_sorrow_to_an_apprehended_likeness_does_not_exclude_an_external_remote_cause:
  fixes image fire :: "'e"
    and immediate remote :: "'e \<Rightarrow> bool"
  assumes "immediate image \<and> remote fire"
      "\<not> immediate fire"
  shows "remote fire \<and> image \<noteq> fire"
  using assms by auto

lemma the_nobility_objection_excludes_action_only_under_the_comparison_that_supplies_the_relevant_causal_power:
  fixes fireRank soulRank :: "nat"
  assumes "fireRank < soulRank"
  shows "\<not> soulRank \<le> fireRank"
  using assms by arith

lemma absence_of_common_matter_excludes_transmutation_under_the_material_communication_principle:
  fixes fire soul :: "'e"
    and sharesMatter transmutesIntoOwnNature :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> a p. transmutesIntoOwnNature a p \<longrightarrow> sharesMatter a p)"
      "\<not> sharesMatter fire soul"
  shows "\<not> transmutesIntoOwnNature fire soul"
  using assms by blast

lemma a_form_received_spiritually_can_perfect_the_knower_without_accounting_for_the_restraint_alleged_as_penal:
  fixes object :: "'e"
    and knownAsForm perfectsKnower imposesRestraint :: "'e \<Rightarrow> bool"
  assumes "knownAsForm object"
      "(\<forall> x. knownAsForm x \<longrightarrow> perfectsKnower x)"
      "\<not> imposesRestraint object"
  shows "perfectsKnower object \<and> \<not> imposesRestraint object"
  using assms by blast

lemma the_pleasure_of_contemplation_does_not_by_itself_exclude_sorrow_about_an_apprehended_harm:
  fixes object :: "'e"
    and intellectuallyKnown harmful :: "'e \<Rightarrow> bool"
  assumes "intellectuallyKnown object \<and> harmful object"
  shows "\<not> ((\<forall> x. intellectuallyKnown x \<longrightarrow> \<not> harmful x))"
  using assms by blast

lemma the_analogy_with_bodily_union_cannot_establish_that_the_soul_is_the_substantial_form_of_fire:
  fixes soul body fire :: "'e"
    and informs retainedBy :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "informs soul body"
      "retainedBy soul fire \<and> \<not> informs soul fire"
  shows "\<not> ((\<forall> s x. retainedBy s x \<longrightarrow> informs s x)) \<and> body \<noteq> fire"
  using assms by auto

lemma the_absence_of_joint_bodily_boundaries_excludes_physical_contact_if_physical_contact_requires_them:
  fixes fire soul :: "'e"
    and contact commonBoundaries :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> a p. contact a p \<longrightarrow> commonBoundaries a p)"
      "\<not> commonBoundaries fire soul"
  shows "\<not> contact fire soul"
  using assms by blast

lemma the_absence_of_an_affected_medium_rules_out_immediate_action_at_distance_under_the_rule_for_an_organic_agent:
  fixes exterior medium :: "'e"
    and directlyAffected affectedIntermediary :: "'e \<Rightarrow> bool"
  assumes "directlyAffected exterior \<longrightarrow> affectedIntermediary medium"
      "\<not> affectedIntermediary medium"
  shows "\<not> directlyAffected exterior"
  using assms by blast

lemma matthews_fire_and_the_shared_incorporeal_condition_support_the_inference_from_demons_to_separated_souls_given_the_transfer_rule:
  fixes demon soul fire :: "'e"
    and suffersFrom :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and incorporeal :: "'e \<Rightarrow> bool"
  assumes "suffersFrom demon fire"
      "incorporeal demon \<and> incorporeal soul"
      "(\<forall> d s. incorporeal d \<longrightarrow> incorporeal s \<longrightarrow> suffersFrom d fire \<longrightarrow> suffersFrom s fire)"
  shows "suffersFrom soul fire"
  using assms by blast

lemma the_correspondence_between_fault_and_penalty_supports_the_proposed_penal_order_under_a_stated_principle_of_measure:
  fixes soul :: "'e"
    and freelySubjectedToCorporeal fittingRestraint :: "'e \<Rightarrow> bool"
  assumes "freelySubjectedToCorporeal soul"
      "(\<forall> s. freelySubjectedToCorporeal s \<longrightarrow> fittingRestraint s)"
  shows "fittingRestraint soul"
  using assms by blast

lemma an_actual_union_of_spiritual_form_and_bodily_matter_defeats_a_blanket_prohibition_on_all_spiritual_bodily_relations:
  fixes soul body :: "'e"
    and spiritual corporeal :: "'e \<Rightarrow> bool"
    and related :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "spiritual soul \<and> corporeal body \<and> related soul body"
  shows "\<not> ((\<forall> s b. spiritual s \<longrightarrow> corporeal b \<longrightarrow> \<not> related s b))"
  using assms by blast

lemma the_sources_instrumental_account_requires_local_relation_imposed_detention_real_impediment_and_apprehension:
  fixes soul fire :: "'e"
    and located detained impeded apprehends grieves :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and instrumental :: "'e \<Rightarrow> bool"
  assumes "located soul fire"
      "instrumental fire"
      "(\<forall> s f. located s f \<longrightarrow> instrumental f \<longrightarrow> detained s f)"
      "(\<forall> s f. detained s f \<longrightarrow> impeded s f)"
      "apprehends soul fire"
      "(\<forall> s f. impeded s f \<longrightarrow> apprehends s f \<longrightarrow> grieves s f)"
  shows "detained soul fire \<and> impeded soul fire \<and> grieves soul fire"
  using assms by blast

lemma a_remote_exterior_cause_can_operate_through_an_inner_apprehension_that_is_the_proximate_cause_of_grief:
  fixes fire apprehension grief :: "'e"
    and remoteGround immediateGround :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "remoteGround fire apprehension \<and> immediateGround apprehension grief"
  shows "(\<exists> intermediate. remoteGround fire intermediate \<and> immediateGround intermediate grief)"
  using assms by blast

lemma an_ordering_by_natural_rank_need_not_agree_with_an_ordering_by_instrumental_authority:
  fixes naturalFire naturalSoul asInstrument actingOverSoul :: "nat"
  assumes "naturalFire < naturalSoul"
      "actingOverSoul < asInstrument"
  shows "naturalFire < naturalSoul \<and> \<not> asInstrument \<le> actingOverSoul"
  using assms by arith

lemma the_material_transmutation_rule_does_not_extend_to_every_case_of_detention:
  fixes fire soul :: "'e"
    and detains transmutes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "detains fire soul \<and> \<not> transmutes fire soul"
  shows "\<not> ((\<forall> a p. detains a p \<longrightarrow> transmutes a p))"
  using assms by blast

lemma restraint_can_be_predicated_without_postulating_an_influx_of_a_form_into_the_restrained_subject:
  fixes fire soul :: "'e"
    and restrains communicatesForm :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "restrains fire soul \<and> \<not> communicatesForm fire soul"
  shows "\<not> ((\<forall> a p. restrains a p \<longrightarrow> communicatesForm a p))"
  using assms by blast

lemma recognition_of_a_real_harm_can_be_grievous_without_making_the_intelligible_form_a_harm_to_the_intellect_as_such:
  fixes object :: "'e"
    and perceivedAsHarm grieves harmsIntellectAsKnown :: "'e \<Rightarrow> bool"
  assumes "perceivedAsHarm object"
      "(\<forall> x. perceivedAsHarm x \<longrightarrow> grieves x)"
      "\<not> harmsIntellectAsKnown object"
  shows "grieves object \<and> \<not> harmsIntellectAsKnown object"
  using assms by blast

lemma the_mover_example_supplies_a_sense_of_contact_that_does_not_require_the_meeting_of_bodily_extremities:
  fixes mover heaven :: "'e"
    and virtualContact surfacesMeet :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "virtualContact mover heaven \<and> \<not> surfacesMeet mover heaven"
  shows "\<not> ((\<forall> a b. virtualContact a b \<longrightarrow> surfacesMeet a b))"
  using assms by blast

lemma a_prisoner_temporarily_outside_can_still_know_the_sentencing_relation_and_be_distressed_by_it:
  fixes prisoner prison :: "'e"
    and outside knowsSentence grieves :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "outside prisoner prison"
      "knowsSentence prisoner prison"
      "(\<forall> p j. knowsSentence p j \<longrightarrow> grieves p j)"
  shows "outside prisoner prison \<and> grieves prisoner prison"
  using assms by blast

end
