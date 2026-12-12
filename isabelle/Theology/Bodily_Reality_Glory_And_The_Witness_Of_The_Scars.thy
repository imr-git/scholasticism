theory Bodily_Reality_Glory_And_The_Witness_Of_The_Scars
  imports Lombard_Resurrection_Memory_And_Suffrages_Arguments The_Senses_Of_Rising_Its_Date_And_Its_Agent
begin

lemma entry_with_the_doors_closed_would_exclude_a_body_on_an_unexceptional_rule_for_spatial_occupancy:
  fixes christ :: "'p"
    and closedEntry realBody :: "'p \<Rightarrow> bool"
  assumes "closedEntry christ"
    "\<forall> p. realBody p \<longrightarrow> \<not> closedEntry p"
  shows "\<not> realBody christ"
  using assms by blast

lemma a_divinely_effected_event_need_not_be_an_intrinsic_capacity_of_all_glorified_bodies:
  fixes entry :: "'e"
    and actual byDivinity :: "'e \<Rightarrow> bool"
  assumes "actual entry"
    "\<forall> e. actual e \<longrightarrow> byDivinity e"
  shows "byDivinity entry \<and> (\<exists>capacities. \<not> capacities entry \<and> byDivinity entry) \<and> (\<exists>capacities. capacities entry \<and> byDivinity entry)"
  using assms by blast

lemma disappearance_would_entail_destruction_if_a_real_body_could_never_cease_to_be_visible_in_any_other_way:
  fixes christ :: "'p"
    and disappeared survives realBody :: "'p \<Rightarrow> bool"
  assumes "disappeared christ"
    "survives christ"
    "\<forall> p. realBody p \<longrightarrow> disappeared p \<longrightarrow> \<not> survives p"
  shows "\<not> realBody christ"
  using assms by blast

lemma a_body_subject_to_spirit_can_cease_to_be_seen_without_becoming_an_incorporeal_spirit:
  fixes risen :: "'e"
    and body incorporeal freed spiritual noLongerSeen :: "'e \<Rightarrow> bool"
  assumes "body risen"
    "freed risen"
    "\<forall> e. body e \<longrightarrow> freed e \<longrightarrow> spiritual e"
    "\<forall> e. body e \<longrightarrow> \<not> incorporeal e"
    "noLongerSeen risen"
  shows "(spiritual risen \<and> \<not> incorporeal risen) \<and> noLongerSeen risen"
proof -
  have sense: "spiritual risen \<and> \<not> incorporeal risen \<and> \<not> (\<forall> e. spiritual e \<longrightarrow> incorporeal e)" by (rule calling_a_risen_body_spiritual_does_not_reclassify_it_as_an_incorporeal_spirit[where risen=risen and body=body and incorporeal=incorporeal and freeOfBurdens=freed and calledSpiritual=spiritual, OF assms(1-4)])
  with assms(5) show ?thesis by blast
qed

lemma a_change_of_apparent_figure_would_entail_a_different_body_under_a_one_to_one_appearance_rule:
  fixes before after :: "'t"
    and appearance :: "'t \<Rightarrow> 'a"
    and sameBody :: "'t \<Rightarrow> 't \<Rightarrow> bool"
  assumes "appearance before \<noteq> appearance after"
    "\<forall> x y. sameBody x y \<longrightarrow> appearance x = appearance y"
  shows "\<not> sameBody before after"
  using assms by blast

lemma fixed_bodily_features_are_compatible_with_a_different_appearance_to_observers:
  fixes earlier later :: "'t"
    and body :: "'t \<Rightarrow> 'b"
    and appearance :: "'t \<Rightarrow> 'a"
  assumes "body earlier = body later"
    "appearance earlier \<noteq> appearance later"
  shows "(body earlier = body later \<and> appearance earlier \<noteq> appearance later) \<and> \<not> (\<forall> a b. body a = body b \<longrightarrow> appearance a = appearance b)"
  using assms by blast

lemma flesh_and_bones_in_luke_exclude_the_disciples_initial_spirit_only_interpretation:
  fixes risen :: "'p"
    and fleshAndBones spiritAlone :: "'p \<Rightarrow> bool"
  assumes "fleshAndBones risen"
    "\<forall> p. spiritAlone p \<longrightarrow> \<not> fleshAndBones p"
  shows "\<not> spiritAlone risen"
  using assms by blast

lemma a_glorious_body_would_be_excluded_if_all_its_appearances_had_to_be_visibly_radiant:
  fixes risen :: "'p"
    and visiblyRadiant glorious :: "'p \<Rightarrow> bool"
  assumes "\<not> visiblyRadiant risen"
    "\<forall> p. glorious p \<longrightarrow> visiblyRadiant p"
  shows "\<not> glorious risen"
  using assms by blast

lemma an_ordinary_colored_appearance_can_occur_when_the_attribute_of_brightness_is_not_manifested:
  fixes risen :: "'p"
    and hasGlory familiar manifestsBrightness :: "'p \<Rightarrow> bool"
  assumes "hasGlory risen"
    "familiar risen \<and> \<not> manifestsBrightness risen"
  shows "(hasGlory risen \<and> familiar risen) \<and> \<not> (\<forall> p. hasGlory p \<longrightarrow> manifestsBrightness p)"
  using assms by blast

lemma the_maxim_that_every_tangible_body_is_corruptible_would_conflict_with_glory:
  fixes risen :: "'p"
    and tangible corruptible glorious :: "'p \<Rightarrow> bool"
  assumes "tangible risen"
    "\<forall> p. tangible p \<longrightarrow> corruptible p"
    "\<forall> p. glorious p \<longrightarrow> \<not> corruptible p"
  shows "\<not> glorious risen"
  using assms by blast

lemma augustines_overflow_from_the_soul_can_explain_incorruptibility_while_tangibility_is_retained:
  fixes christ :: "'p"
    and soulGlory unhindered bodyGlory tangible :: "'p \<Rightarrow> bool"
  assumes "soulGlory christ"
    "unhindered christ"
    "\<forall> p. soulGlory p \<longrightarrow> unhindered p \<longrightarrow> bodyGlory p"
    "tangible christ"
  shows "(bodyGlory christ \<and> tangible christ) \<and> \<not> (\<forall> p. tangible p \<longrightarrow> \<not> bodyGlory p)"
proof -
  have glory: "bodyGlory christ" by (rule the_unimpeded_glory_of_the_soul_reaches_the_resumed_body[where christ=christ and soulGlorified=soulGlory and overflowUnimpeded=unhindered and bodyGlorified=bodyGlory, OF assms(1-3)])
  with assms(4) show ?thesis by blast
qed

lemma eating_would_exclude_a_spiritual_body_if_every_use_of_food_expressed_necessity:
  fixes christ :: "'p"
    and eats needsFood spiritual :: "'p \<Rightarrow> bool"
  assumes "eats christ"
    "\<forall> p. eats p \<longrightarrow> needsFood p"
    "\<forall> p. spiritual p \<longrightarrow> \<not> needsFood p"
  shows "\<not> spiritual christ"
  using assms by blast

lemma an_act_of_eating_can_manifest_bodily_power_without_implying_a_need_for_food:
  fixes christ :: "'p"
    and ate neededFood couldEat :: "'p \<Rightarrow> bool"
  assumes "ate christ"
    "\<forall> p. ate p \<longrightarrow> couldEat p"
    "\<not> neededFood christ"
  shows "(couldEat christ \<and> \<not> neededFood christ) \<and> \<not> (\<forall> p. ate p \<longrightarrow> neededFood p)"
  using assms by blast

lemma philippians_identifies_the_glorious_body_of_christ_as_the_pattern_of_conformity:
  fixes people christ :: "'p"
    and conformedTo :: "'p \<Rightarrow> 'p \<Rightarrow> bool"
    and glorious :: "'p \<Rightarrow> bool"
  assumes "conformedTo people christ \<and> glorious christ"
  shows "\<exists> p. conformedTo people p \<and> glorious p"
  using assms by blast

lemma the_exclusion_of_flesh_and_blood_would_exclude_bodily_integrity_under_a_material_only_reading:
  fixes risen :: "'p"
    and fleshAndBlood inKingdom :: "'p \<Rightarrow> bool"
  assumes "inKingdom risen"
    "\<forall> p. fleshAndBlood p \<longrightarrow> \<not> inKingdom p"
  shows "\<not> fleshAndBlood risen"
  using assms by blast

lemma the_next_clause_of_first_corinthians_supports_a_distinction_between_bodily_substance_and_corruption:
  fixes risen :: "'p"
    and bodily corrupt inKingdom :: "'p \<Rightarrow> bool"
  assumes "bodily risen"
    "inKingdom risen"
    "\<forall> p. inKingdom p \<longrightarrow> \<not> corrupt p"
  shows "(bodily risen \<and> \<not> corrupt risen) \<and> \<not> (\<forall> p. bodily p \<longrightarrow> corrupt p)"
  using assms by blast

lemma retaining_a_constituent_would_require_corruptibility_if_its_usual_conditions_were_inseparable_from_it:
  fixes body :: "'p"
    and hasHumors corruptible :: "'p \<Rightarrow> bool"
  assumes "\<not> corruptible body"
    "\<forall> p. hasHumors p \<longrightarrow> corruptible p"
  shows "\<not> hasHumors body"
  using assms by blast

lemma retaining_shape_and_motion_does_not_logically_require_retaining_fatigue_and_corruption:
  fixes risen :: "'p"
    and shape moves fatigued :: "'p \<Rightarrow> bool"
  assumes "shape risen \<and> moves risen"
    "\<not> fatigued risen"
  shows "(shape risen \<and> moves risen) \<and> \<not> (\<forall> p. moves p \<longrightarrow> fatigued p)"
  using assms by blast

lemma the_relic_objection_requires_both_provenance_from_the_suffering_body_and_exclusion_from_the_risen_body:
  fixes token :: "'m"
    and belongs restored :: "'m \<Rightarrow> bool"
  assumes "belongs token"
    "\<not> restored token"
  shows "\<not> (\<forall> m. belongs m \<longrightarrow> restored m)"
  using assms by blast

lemma the_integrity_claim_does_not_authenticate_the_reported_provenance_of_a_relic:
  fixes token :: "'m"
    and belongs restored :: "'m \<Rightarrow> bool"
  assumes "\<forall> m. belongs m \<longrightarrow> restored m"
    "\<not> restored token"
  shows "\<not> belongs token"
proof
  assume member: "belongs token"
  have "restored token" by (rule bodily_integrity_requires_the_members_belonging_to_true_human_nature[where member=token and belongsToIntegrity=belongs and restored=restored, OF member assms(1)])
  with assms(2) show False by blast
qed

lemma lukes_attributes_of_flesh_and_bones_supply_two_distinct_constituents_in_the_claim_of_integrity:
  fixes flesh bones :: "'m"
    and present :: "'m \<Rightarrow> bool"
  assumes "present flesh \<and> present bones"
    "flesh \<noteq> bones"
  shows "\<exists> a b. a \<noteq> b \<and> present a \<and> present b"
  using assms by blast

lemma scars_would_conflict_with_incorruption_if_they_always_amounted_to_a_current_defect:
  fixes risen :: "'p"
    and scarred defective :: "'p \<Rightarrow> bool"
  assumes "\<not> defective risen"
    "\<forall> p. scarred p \<longrightarrow> defective p"
  shows "\<not> scarred risen"
  using assms by blast

lemma a_healed_mark_can_bear_witness_to_virtue_without_a_present_injury:
  fixes christ :: "'p"
    and scars witness injured :: "'p \<Rightarrow> bool"
  assumes "scars christ"
    "\<forall> p. scars p \<longrightarrow> witness p"
    "\<not> injured christ"
  shows "(witness christ \<and> \<not> injured christ) \<and> \<not> (\<forall> p. scars p \<longrightarrow> injured p)"
proof -
  have distinction: "witness christ \<and> \<not> injured christ" by (rule the_presence_of_scars_can_ground_testimony_without_present_injury[where body=christ and retainsScars=scars and bearsWitness=witness and currentlyWounded=injured, OF assms(1-3)])
  with assms(1,3) show ?thesis by blast
qed

lemma any_break_in_continuity_would_preclude_integrity_if_continuity_were_its_only_measure:
  fixes risen :: "'p"
    and discontinuity intact :: "'p \<Rightarrow> bool"
  assumes "intact risen"
    "\<forall> p. discontinuity p \<longrightarrow> \<not> intact p"
  shows "\<not> discontinuity risen"
  using assms by blast

lemma the_source_assigns_an_additional_testimonial_use_to_thomass_touch:
  fixes thomas others :: "'p"
    and benefitsSight benefitsTouch :: "'p \<Rightarrow> bool"
  assumes "benefitsSight thomas"
    "benefitsTouch others"
    "thomas \<noteq> others"
  shows "\<exists> witness audience. witness \<noteq> audience \<and> benefitsSight witness \<and> benefitsTouch audience"
  using assms by blast

lemma ending_the_initial_confirmation_would_remove_the_scars_only_if_confirmation_were_their_sole_end:
  fixes after :: "'t"
    and neededForAssurance reasonForScars :: "'t \<Rightarrow> bool"
  assumes "\<not> neededForAssurance after"
    "\<forall> t. reasonForScars t \<longrightarrow> neededForAssurance t"
  shows "\<not> reasonForScars after"
  using assms by blast

lemma a_lasting_end_can_ground_the_scars_after_a_temporary_purpose_has_been_fulfilled:
  fixes later :: "'t"
    and reassurance signOfMercy rationale :: "'t \<Rightarrow> bool"
  assumes "\<not> reassurance later"
    "signOfMercy later"
    "\<forall> t. signOfMercy t \<longrightarrow> rationale t"
  shows "(rationale later \<and> \<not> reassurance later) \<and> \<not> (\<forall> t. rationale t \<longrightarrow> reassurance t)"
  using assms by blast

lemma the_invitation_to_thomas_in_john_requires_identifiable_marks_at_the_appearance:
  fixes appearance :: "'t"
    and invited marksAvailable :: "'t \<Rightarrow> bool"
  assumes "invited appearance"
    "\<forall> t. invited t \<longrightarrow> marksAvailable t"
  shows "marksAvailable appearance"
  using assms by blast

end
