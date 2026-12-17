theory Aquinas_TertiaEucharisticPresence
  imports Aquinas_TertiaConfirmationAndEucharist Lombard_Real_Presence_And_Conversion_Arguments Aquinas_Infinity
begin

lemma identical_sensible_appearances_are_compatible_with_a_difference_in_what_faith_affirms:
  fixes before after :: "'e"
    and sensibleProfile :: "'e \<Rightarrow> 'f"
    and realPresence :: "'e \<Rightarrow> bool"
  assumes "sensibleProfile before = sensibleProfile after"
      "\<not> realPresence before"
      "realPresence after"
  shows "\<not> ((\<forall> x y. sensibleProfile x = sensibleProfile y \<longrightarrow> (realPresence x \<longleftrightarrow> realPresence y)))"
  using assms by blast

lemma new_presence_without_local_arrival_requires_conversion_under_the_given_alternatives:
  fixes consecration :: "'e"
    and beginsPresence localArrival conversion breadRemains :: "'e \<Rightarrow> bool"
  assumes "beginsPresence consecration"
      "(\<forall> x. beginsPresence x \<longrightarrow> localArrival x \<or> conversion x)"
      "\<not> localArrival consecration"
      "(\<forall> x. conversion x \<longrightarrow> \<not> breadRemains x)"
  shows "conversion consecration \<and> \<not> breadRemains consecration"
  using assms by blast

lemma conversion_into_a_positive_terminus_excludes_simple_annihilation:
  fixes change :: "'e"
    and convertsIntoBody simpleAnnihilation hasPositiveTerminus :: "'e \<Rightarrow> bool"
  assumes "convertsIntoBody change"
      "(\<forall> x. convertsIntoBody x \<longrightarrow> hasPositiveTerminus x)"
      "(\<forall> x. simpleAnnihilation x \<longrightarrow> \<not> hasPositiveTerminus x)"
  shows "\<not> simpleAnnihilation change"
  using assms by blast

lemma conversion_of_the_whole_substance_excludes_a_merely_formal_alteration_with_common_matter:
  fixes change :: "'e"
    and wholeSubstanceConverted commonMaterialSubject merelyFormalChange :: "'e \<Rightarrow> bool"
  assumes "wholeSubstanceConverted change"
      "(\<forall> x. wholeSubstanceConverted x \<longrightarrow> \<not> commonMaterialSubject x)"
      "(\<forall> x. merelyFormalChange x \<longrightarrow> commonMaterialSubject x)"
  shows "\<not> merelyFormalChange change"
  using assms by blast

lemma the_persistence_of_the_appearances_does_not_entail_persistence_of_bread:
  fixes after :: "'e"
    and breadAppearance breadSubstance :: "'e \<Rightarrow> bool"
  assumes "breadAppearance after"
      "\<not> breadSubstance after"
  shows "\<not> ((\<forall> x. breadAppearance x \<longrightarrow> breadSubstance x))"
  using assms by blast

lemma persistence_of_the_breads_substantial_form_conflicts_with_total_conversion:
  fixes rite :: "'e"
    and substantialFormRemains somethingSubstantialRemains totalConversion :: "'e \<Rightarrow> bool"
  assumes "totalConversion rite"
      "(\<forall> x. totalConversion x \<longrightarrow> \<not> somethingSubstantialRemains x)"
      "(\<forall> x. substantialFormRemains x \<longrightarrow> somethingSubstantialRemains x)"
  shows "\<not> substantialFormRemains rite"
  using assms by blast

lemma a_successive_preparation_would_require_a_persisting_subject_of_preparation:
  fixes conversion :: "'e"
    and progressivePreparation commonSubject :: "'e \<Rightarrow> bool"
  assumes "\<not> commonSubject conversion"
      "(\<forall> x. progressivePreparation x \<longrightarrow> commonSubject x)"
  shows "\<not> progressivePreparation conversion"
  using assms by blast

lemma the_same_appearances_can_connect_two_terms_without_a_substance_common_to_both:
  fixes old new :: "'e"
    and before after :: "'f"
    and under :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and sameAppearances :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "under old before"
      "under new after"
      "sameAppearances before after"
      "old \<noteq> new"
  shows "((\<exists> x y. under old x \<and> under new y \<and> sameAppearances x y)) \<and> old \<noteq> new"
  using assms by blast

definition presentByConcomitance :: "('s \<Rightarrow> 'r \<Rightarrow> bool) \<Rightarrow> ('r \<Rightarrow> 'r \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> 'r \<Rightarrow> bool" where
  "presentByConcomitance direct joined sign reality = (\<exists>directTerm. direct sign directTerm \<and> joined directTerm reality)"

lemma actual_union_with_the_direct_term_supplies_a_witness_for_concomitance:
  fixes sign :: "'e"
    and body soul :: "'f"
    and direct :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and joined :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "direct sign body"
      "joined body soul"
  shows "presentByConcomitance direct joined sign soul"
  using assms unfolding presentByConcomitance_def by blast

lemma mutual_union_supplies_concomitant_presence_under_both_species:
  fixes breadSign wineSign :: "'e"
    and body blood :: "'f"
    and direct :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and joined :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "direct breadSign body"
      "direct wineSign blood"
      "joined body blood"
      "joined blood body"
  shows "presentByConcomitance direct joined breadSign blood \<and> presentByConcomitance direct joined wineSign body"
  using assms unfolding presentByConcomitance_def by blast

lemma presence_in_each_portion_does_not_require_dividing_the_body_into_different_referents:
  fixes first second :: "'e"
    and body :: "'f"
    and presentUnder :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "(\<forall> p. presentUnder body p)"
      "first \<noteq> second"
  shows "(\<exists> x. presentUnder x first \<and> presentUnder x second \<and> first \<noteq> second)"
  using assms by blast

lemma real_union_with_the_body_accounts_for_presence_of_dimensive_quantity:
  fixes sign :: "'e"
    and body quantity :: "'f"
    and direct :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and joined :: "'f \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "direct sign body"
      "joined body quantity"
  shows "presentByConcomitance direct joined sign quantity"
  using assms unfolding presentByConcomitance_def by blast

lemma substantial_presence_under_anothers_dimensions_is_distinct_from_local_circumscription:
  fixes body :: "'e"
    and underForeignDimensions locallyCircumscribed throughOwnDimensions :: "'e \<Rightarrow> bool"
  assumes "underForeignDimensions body"
      "(\<forall> x. underForeignDimensions x \<longrightarrow> \<not> throughOwnDimensions x)"
      "(\<forall> x. locallyCircumscribed x \<longrightarrow> throughOwnDimensions x)"
  shows "\<not> locallyCircumscribed body"
  using assms by blast

lemma cessation_of_the_species_can_end_sacramental_presence_without_local_departure:
  fixes event :: "'e"
    and speciesCease sacramentalPresenceEnds localDeparture :: "'e \<Rightarrow> bool"
  assumes "speciesCease event"
      "(\<forall> x. speciesCease x \<longrightarrow> sacramentalPresenceEnds x)"
      "\<not> localDeparture event"
  shows "sacramentalPresenceEnds event \<and> \<not> localDeparture event"
  using assms by blast

lemma a_substance_under_alien_accidents_lies_beyond_the_proper_object_of_bodily_sight:
  fixes object :: "'e"
    and directlySightAvailable appearsThroughOwnQualities :: "'e \<Rightarrow> bool"
  assumes "\<not> appearsThroughOwnQualities object"
      "(\<forall> x. directlySightAvailable x \<longrightarrow> appearsThroughOwnQualities x)"
  shows "\<not> directlySightAvailable object"
  using assms by blast

lemma an_extraordinary_appearance_can_change_what_is_seen_while_the_sacramental_dimensions_remain:
  fixes caseOfAppearance :: "'e"
    and dimensionsRemain alteredVisibleForm sacramentalPresence :: "'e \<Rightarrow> bool"
  assumes "dimensionsRemain caseOfAppearance"
      "alteredVisibleForm caseOfAppearance"
      "(\<forall> x. dimensionsRemain x \<longrightarrow> sacramentalPresence x)"
  shows "alteredVisibleForm caseOfAppearance \<and> sacramentalPresence caseOfAppearance"
  using assms by blast

lemma the_argument_from_motion_excludes_total_conversion_only_by_extending_a_common_subject_to_every_change:
  fixes eucharist :: "'change"
    and conversion change subject :: "'change \<Rightarrow> bool"
  assumes general: "\<forall>x. conversion x \<longrightarrow> change x"
    and extension: "\<forall>x. change x \<longrightarrow> subject x"
    and substance: "\<not> subject eucharist"
  shows "\<not> conversion eucharist"
  using assms by blast

lemma the_examples_of_air_and_food_exclude_total_conversion_only_if_every_target_form_must_appear_in_the_source_matter:
  fixes air food sacred :: "'change"
    and converted formInPriorMatter :: "'change \<Rightarrow> bool"
  assumes examples: "converted air \<and> converted food"
    and transfer: "\<forall>x. converted x \<longrightarrow> formInPriorMatter x"
    and body: "\<not> formInPriorMatter sacred"
  shows "(formInPriorMatter air \<and> formInPriorMatter food) \<and> \<not> converted sacred"
  using assms by blast

lemma the_argument_from_white_and_black_needs_a_rule_for_every_agent_about_the_division_of_designated_matter:
  fixes colors matter :: "'pair"
    and divided convertsAsSuch wholeConverts :: "'pair \<Rightarrow> bool"
  assumes forms: "divided colors"
    and materialDivision: "divided matter"
    and extension: "\<forall>p. divided p \<longrightarrow> \<not> convertsAsSuch p"
    and whole: "\<forall>p. wholeConverts p \<longrightarrow> convertsAsSuch p"
  shows "\<not> convertsAsSuch colors \<and> \<not> wholeConverts matter"
  using assms by blast

lemma the_homilys_unseen_giver_and_a_real_change_of_the_gift_exclude_the_claim_of_absolute_impossibility:
  fixes priest gift :: "'entity"
    and hidden seen changed possible :: "'entity \<Rightarrow> bool"
    and effects :: "'entity \<Rightarrow> 'entity \<Rightarrow> bool"
  assumes author: "hidden priest"
    and appearance: "seen gift"
    and agency: "effects priest gift"
    and efficacy: "\<forall>x y. effects x y \<longrightarrow> changed y"
    and visibility: "\<forall>x. hidden x \<longrightarrow> \<not> seen x"
    and actuality: "\<forall>y. changed y \<longrightarrow> possible y"
  shows "(changed gift \<and> possible gift \<and> \<not> seen priest) \<and> \<not> (\<forall>y. seen y \<longrightarrow> \<not> possible y)"
proof -
 note cited = the_invisible_priest_can_effect_a_change_in_the_visible_gift_without_being_what_is_seen[where priest=priest and gift=gift and hidden=hidden and seen=seen and changed=changed and effectsChange=effects, OF author appearance agency efficacy visibility]
 show ?thesis using cited actuality appearance by blast
qed

lemma the_new_sacramental_presence_and_unbounded_divine_action_reach_a_change_of_the_whole_substance:
  fixes god :: "'entity"
    and altar :: "'event"
    and receives :: "'entity \<Rightarrow> 'entity \<Rightarrow> bool"
    and limited reachesAll :: "'entity \<Rightarrow> bool"
    and begins moves conversion remains divineWork whole commonSubject formal :: "'event \<Rightarrow> bool"
  assumes limitation: "\<forall>a. limited a \<longrightarrow> (\<exists>x. receives x a)"
    and subsists: "\<forall>x. \<not> receives x god"
    and actuality: "\<forall>a. \<not> limited a \<longrightarrow> reachesAll a"
    and presence: "begins altar"
    and options: "\<forall>x. begins x \<longrightarrow> moves x \<or> conversion x"
    and location: "\<not> moves altar"
    and terminus: "\<forall>x. conversion x \<longrightarrow> \<not> remains x"
    and institution: "divineWork altar"
    and extent: "\<forall>x. reachesAll god \<longrightarrow> divineWork x \<longrightarrow> conversion x \<longrightarrow> whole x"
    and totality: "\<forall>x. whole x \<longrightarrow> \<not> commonSubject x"
    and formalRule: "\<forall>x. formal x \<longrightarrow> commonSubject x"
  shows "(\<not> limited god \<and> reachesAll god) \<and> (conversion altar \<and> \<not> remains altar \<and> whole altar \<and> \<not> formal altar)"
proof -
 note unbounded = subsisting_act_is_unbounded[where god=god and receives=receives and limited=limited, OF limitation subsists]
 have all_being: "reachesAll god" using actuality unbounded by blast
 note arrival = new_presence_without_local_arrival_requires_conversion_under_the_given_alternatives[where consecration=altar and beginsPresence=begins and localArrival=moves and conversion=conversion and breadRemains=remains, OF presence options location terminus]
 have total: "whole altar" using extent all_being institution arrival by blast
 note excluded = conversion_of_the_whole_substance_excludes_a_merely_formal_alteration_with_common_matter[where change=altar and wholeSubstanceConverted=whole and commonMaterialSubject=commonSubject and merelyFormalChange=formal, OF total totality formalRule]
 show ?thesis using unbounded all_being arrival total excluded by blast
qed

lemma ambroses_virginal_birth_and_the_johannine_words_exclude_an_unrestricted_appeal_to_the_ordinary_course_of_nature:
  fixes nativity sacrament :: "'event"
    and divine ordinary spirituallyTaught governedByEarthlyRules :: "'event \<Rightarrow> bool"
  assumes work: "divine nativity"
    and birth: "\<not> ordinary nativity"
    and word: "spirituallyTaught sacrament"
    and spiritualReading: "\<forall>x. spirituallyTaught x \<longrightarrow> \<not> governedByEarthlyRules x"
  shows "\<not> (\<forall>x. divine x \<longrightarrow> ordinary x) \<and> \<not> governedByEarthlyRules sacrament"
proof -
 note example = a_divine_act_beyond_the_ordinary_order_refutes_an_ordinary_limit_on_divine_power[where conception=nativity and divinelyEffected=divine and ordinary=ordinary, OF work birth]
 show ?thesis using example spiritualReading word by blast
qed

lemma lombards_sensory_exclusion_and_aquinass_positive_specification_of_the_mode_have_different_premises:
  fixes actual formal substantial other :: "'mode"
    and sameSensible whole :: "'mode \<Rightarrow> bool"
  assumes continuity: "sameSensible actual"
    and formalChange: "\<not> sameSensible formal"
    and alternatives: "actual = formal \<or> actual = substantial \<or> actual = other"
    and institution: "whole actual"
    and criterion: "\<forall>mode. whole mode \<longrightarrow> mode = substantial"
  shows "(actual \<noteq> formal \<and> (actual = substantial \<or> actual = other)) \<and> actual = substantial"
proof -
 note limits = the_continuity_of_appearance_taste_and_weight_excludes_formal_change_in_the_specified_sense_without_deciding_every_alternative[where actual=actual and formal=formal and substantial=substantial and other=other and sameSensible=sameSensible, OF continuity formalChange alternatives]
 show ?thesis using limits criterion institution by blast
qed

lemma the_two_terms_of_a_conversion_can_support_its_order_without_supplying_one_continuing_material_subject:
  fixes sacred :: "'event"
    and source target :: "'term"
    and fromTerm intoTerm :: "'event \<Rightarrow> 'term \<Rightarrow> bool"
    and ordered :: "'term \<Rightarrow> 'term \<Rightarrow> bool"
    and whole commonMatter :: "'event \<Rightarrow> bool"
  assumes ends: "fromTerm sacred source \<and> intoTerm sacred target"
    and relation: "\<forall>x s t. fromTerm x s \<longrightarrow> intoTerm x t \<longrightarrow> ordered s t"
    and change: "whole sacred"
    and totality: "\<forall>x. whole x \<longrightarrow> \<not> commonMatter x"
  shows "ordered source target \<and> \<not> commonMatter sacred \<and> \<not> (\<forall>x. fromTerm x source \<longrightarrow> intoTerm x target \<longrightarrow> commonMatter x)"
  using assms by blast

lemma a_new_form_in_the_prior_matter_is_required_for_an_ordinary_formal_change_but_not_for_conversion_of_the_whole:
  fixes natural sacred :: "'event"
    and formal whole retainsMatter newFormInMatter :: "'event \<Rightarrow> bool"
  assumes ordinary: "formal natural"
    and material: "\<forall>x. formal x \<longrightarrow> newFormInMatter x"
    and reception: "\<forall>x. newFormInMatter x \<longrightarrow> retainsMatter x"
    and complete: "whole sacred"
    and totality: "\<forall>x. whole x \<longrightarrow> \<not> retainsMatter x"
  shows "(newFormInMatter natural \<and> retainsMatter natural) \<and> \<not> newFormInMatter sacred \<and> \<not> formal sacred"
  using assms by blast

lemma distinctness_of_designated_matter_limits_finite_conversion_without_putting_either_term_outside_being:
  fixes natural creator :: "'agent"
    and source target :: "'term"
    and determinate allBeing :: "'agent \<Rightarrow> bool"
    and existsAsBeing :: "'term \<Rightarrow> bool"
    and canConvertWhole :: "'agent \<Rightarrow> 'term \<Rightarrow> 'term \<Rightarrow> bool"
  assumes parts: "source \<noteq> target \<and> existsAsBeing source \<and> existsAsBeing target"
    and finite: "determinate natural"
    and limitRule: "\<forall>a s t. determinate a \<longrightarrow> s \<noteq> t \<longrightarrow> \<not> canConvertWhole a s t"
    and infinite: "allBeing creator"
    and competence: "\<forall>a s t. allBeing a \<longrightarrow> existsAsBeing s \<longrightarrow> existsAsBeing t \<longrightarrow> canConvertWhole a s t"
  shows "(\<not> canConvertWhole natural source target \<and> canConvertWhole creator source target) \<and> \<not> (\<forall>a. \<not> canConvertWhole a source target)"
  using assms by blast

lemma regeneration_in_the_homily_refutes_a_general_rule_that_real_divine_effects_must_alter_visible_measure:
  fixes baptism sacrament :: "'event"
    and regenerated changedInside changedMeasure attested :: "'event \<Rightarrow> bool"
  assumes renewal: "regenerated baptism"
    and grace: "\<forall>x. regenerated x \<longrightarrow> changedInside x"
    and stature: "\<not> changedMeasure baptism"
    and institution: "attested sacrament"
    and voice: "\<forall>x. attested x \<longrightarrow> changedInside x"
  shows "(changedInside baptism \<and> \<not> changedMeasure baptism) \<and> \<not> (\<forall>x. changedInside x \<longrightarrow> changedMeasure x) \<and> changedInside sacrament"
  using assms by blast

lemma a_created_agents_determinate_act_restricts_the_term_of_its_action_to_a_formal_change:
  fixes created determinate :: "'agent \<Rightarrow> bool"
    and actsOn specified :: "'agent \<Rightarrow> 'event \<Rightarrow> bool"
    and formal whole :: "'event \<Rightarrow> bool"
  assumes finite: "\<forall>a. created a \<longrightarrow> determinate a"
    and scope: "\<forall>a x. determinate a \<longrightarrow> actsOn a x \<longrightarrow> specified a x"
    and form: "\<forall>a x. specified a x \<longrightarrow> formal x"
    and exclusive: "\<forall>x. whole x \<longrightarrow> \<not> formal x"
  shows "(\<forall>a x. created a \<longrightarrow> actsOn a x \<longrightarrow> formal x) \<and> (\<forall>a x. created a \<longrightarrow> whole x \<longrightarrow> \<not> actsOn a x)"
  using assms by blast

end
