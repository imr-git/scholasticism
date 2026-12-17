theory Aquinas_SupplementParticipationAndSacramentalOrder
  imports Aquinas_SupplementRenewedDangerAndRepetition
begin

lemma christian_liberty_would_exclude_order_if_every_relation_of_subjection_were_servile:
  fixes church :: "'e"
    and ordered hasSubjection servile freeInChrist :: "'e \<Rightarrow> bool"
  assumes "freeInChrist church"
      "(\<forall> x. freeInChrist x \<longrightarrow> \<not> servile x)"
      "(\<forall> x. ordered x \<longrightarrow> hasSubjection x)"
      "(\<forall> x. hasSubjection x \<longrightarrow> servile x)"
  shows "\<not> ordered church"
  using assms by blast

lemma mutual_humility_would_exclude_office_if_judgments_of_merit_determined_relative_office:
  fixes minister neighbor :: "'e"
    and esteemsSuperior officeAbove :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "esteemsSuperior minister neighbor"
      "(\<forall> x y. esteemsSuperior x y \<longrightarrow> \<not> officeAbove x y)"
  shows "\<not> officeAbove minister neighbor"
  using assms by blast

lemma common_nature_and_unknown_merits_exclude_rank_only_if_one_of_those_two_differences_must_ground_it:
  fixes people :: "'e"
    and ranked distinctNatures knownGraceDifferences :: "'e \<Rightarrow> bool"
  assumes "\<not> distinctNatures people"
      "\<not> knownGraceDifferences people"
      "(\<forall> x. ranked x \<longrightarrow> distinctNatures x \<or> knownGraceDifferences x)"
  shows "\<not> ranked people"
  using assms by blast

lemma the_order_of_what_comes_from_god_applies_to_the_church_on_the_stated_account_of_its_origin:
  fixes church :: "'e"
    and fromGod ordered :: "'e \<Rightarrow> bool"
  assumes "fromGod church"
      "(\<forall> x. fromGod x \<longrightarrow> ordered x)"
  shows "ordered church"
  using assms by blast

lemma order_at_both_ends_supports_an_ordered_intermediate_state_under_a_continuity_principle:
  fixes nature church glory :: "'e"
    and liesBetween :: "'e \<Rightarrow> 'e \<Rightarrow> 'e \<Rightarrow> bool"
    and orderPresent :: "'e \<Rightarrow> bool"
  assumes "liesBetween church nature glory"
      "orderPresent nature \<and> orderPresent glory"
      "(\<forall> m x y. liesBetween m x y \<longrightarrow> orderPresent x \<longrightarrow> orderPresent y \<longrightarrow> orderPresent m)"
  shows "orderPresent church"
  using assms by blast

lemma authority_exercised_for_subjects_can_be_ordered_without_exhibiting_the_servitude_opposed_to_liberty:
  fixes office :: "'e"
    and ordered benefitsSubjects usesForOwnBenefit servile :: "'e \<Rightarrow> bool"
  assumes "ordered office \<and> benefitsSubjects office"
      "\<not> usesForOwnBenefit office"
      "(\<forall> x. servile x \<longrightarrow> usesForOwnBenefit x)"
  shows "(\<exists> x. ordered x \<and> benefitsSubjects x \<and> \<not> servile x)"
  using assms by blast

lemma the_same_person_can_esteem_another_above_him_in_merit_while_holding_a_higher_office:
  fixes minister neighbor :: "'e"
    and esteemsGreaterMerit officeAbove :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "esteemsGreaterMerit minister neighbor"
      "officeAbove minister neighbor"
  shows "\<not> ((\<forall> x y. esteemsGreaterMerit x y \<longrightarrow> \<not> officeAbove x y))"
  using assms by blast

lemma the_order_of_a_cause_of_grace_can_be_identified_by_power_without_measuring_recipients_grace:
  fixes minister other :: "'e"
    and powerRank graceRank :: "'e \<Rightarrow> 'f"
  assumes "powerRank minister \<noteq> powerRank other"
      "graceRank minister = graceRank other"
  shows "\<not> ((\<forall> x y. graceRank x = graceRank y \<longrightarrow> powerRank x = powerRank y))"
  using assms by blast

lemma the_objection_to_a_genus_taken_from_a_part_requires_identifying_the_exterior_seal_with_the_interior_character:
  fixes sealName character :: "'e"
    and strictlyPartial admissibleGenus :: "'e \<Rightarrow> bool"
  assumes "sealName = character"
      "strictlyPartial character"
      "(\<forall> x. strictlyPartial x \<longrightarrow> \<not> admissibleGenus x)"
  shows "\<not> admissibleGenus sealName"
  using assms by blast

lemma the_omission_of_character_from_baptisms_definition_transfers_only_if_shared_effects_have_the_same_definitional_rank:
  fixes baptism orders :: "'e"
    and imprints definesByCharacter :: "'e \<Rightarrow> bool"
  assumes "imprints baptism \<and> imprints orders"
      "\<not> definesByCharacter baptism"
      "(\<forall> x y. imprints x \<longrightarrow> imprints y \<longrightarrow> (definesByCharacter x \<longleftrightarrow> definesByCharacter y))"
  shows "\<not> definesByCharacter orders"
  using assms by blast

lemma a_definition_by_sign_and_unspecified_spiritual_power_would_cover_baptism_as_well_as_orders:
  fixes baptism orders :: "'e"
    and sign grantsPower fitsFormula :: "'e \<Rightarrow> bool"
  assumes "baptism \<noteq> orders"
      "sign baptism \<and> grantsPower baptism"
      "(\<forall> x. sign x \<longrightarrow> grantsPower x \<longrightarrow> fitsFormula x)"
  shows "(\<exists> x. fitsFormula x \<and> x \<noteq> orders)"
  using assms by blast

lemma participation_on_the_lower_side_of_a_relation_need_not_bring_the_power_of_superiority:
  fixes lower :: "'e"
    and inOrderRelation powerOfPreeminence :: "'e \<Rightarrow> bool"
  assumes "inOrderRelation lower"
      "\<not> powerOfPreeminence lower"
  shows "\<not> ((\<forall> x. inOrderRelation x \<longrightarrow> powerOfPreeminence x))"
  using assms by blast

lemma an_exterior_sign_and_an_enduring_interior_character_can_differ_as_to_persistence:
  fixes exterior interior :: "'e"
    and persistsAfterConferral :: "'e \<Rightarrow> bool"
  assumes "\<not> persistsAfterConferral exterior"
      "persistsAfterConferral interior"
  shows "exterior \<noteq> interior"
  using assms by metis

lemma different_principal_effects_support_different_definitions_despite_a_shared_character:
  fixes baptism orders :: "'e"
    and cleansing power :: "'f"
    and principal :: "'e \<Rightarrow> 'f"
  assumes "cleansing \<noteq> power"
      "principal baptism = cleansing"
      "principal orders = power"
  shows "principal baptism \<noteq> principal orders"
  using assms by metis

lemma receptivity_in_baptism_fails_to_satisfy_a_definition_requiring_active_preeminent_power:
  fixes baptism :: "'e"
    and receivesCapacity activeMinisterialPower fitsDefinition :: "'e \<Rightarrow> bool"
  assumes "receivesCapacity baptism \<and> \<not> activeMinisterialPower baptism"
      "(\<forall> x. fitsDefinition x \<longrightarrow> activeMinisterialPower x)"
  shows "receivesCapacity baptism \<and> \<not> fitsDefinition baptism"
  using assms by blast

lemma a_relation_shared_by_two_endpoints_can_determine_a_different_predicate_of_rank_at_only_one:
  fixes higher lower :: "'e"
    and participatesInRelation holdsEminentGrade :: "'e \<Rightarrow> bool"
  assumes "participatesInRelation higher \<and> participatesInRelation lower"
      "holdsEminentGrade higher \<and> \<not> holdsEminentGrade lower"
  shows "((\<exists> x. participatesInRelation x \<and> holdsEminentGrade x)) \<and> ((\<exists> x. participatesInRelation x \<and> \<not> holdsEminentGrade x))"
  using assms by blast

lemma the_absence_of_material_meaning_in_the_name_excludes_a_sacrament_only_if_the_name_expresses_every_constituent:
  fixes order :: "'e"
    and materialNamed materiallyConferred sacrament :: "'e \<Rightarrow> bool"
  assumes "\<not> materialNamed order"
      "(\<forall> x. materiallyConferred x \<longrightarrow> materialNamed x)"
      "(\<forall> x. sacrament x \<longrightarrow> materiallyConferred x)"
  shows "\<not> sacrament order"
  using assms by blast

lemma angelic_order_excludes_human_sacramentality_only_if_the_same_classification_holds_across_the_two_states:
  fixes angels humans :: "'e"
    and hasOrder sacramentalOrder :: "'e \<Rightarrow> bool"
  assumes "hasOrder angels \<and> \<not> sacramentalOrder angels"
      "hasOrder humans"
      "(\<forall> x y. hasOrder x \<longrightarrow> hasOrder y \<longrightarrow> (sacramentalOrder x \<longleftrightarrow> sacramentalOrder y))"
  shows "\<not> sacramentalOrder humans"
  using assms by blast

lemma royal_consecration_tests_an_argument_for_sacramentality_based_on_anointing_alone:
  fixes kingship :: "'e"
    and conferredWithAnointing sacrament :: "'e \<Rightarrow> bool"
  assumes "conferredWithAnointing kingship"
      "\<not> sacrament kingship"
  shows "\<not> ((\<forall> x. conferredWithAnointing x \<longrightarrow> sacrament x))"
  using assms by blast

lemma the_received_enumeration_places_orders_among_the_sacraments:
  fixes orders :: "'e"
    and listedAmongSeven sacrament :: "'e \<Rightarrow> bool"
  assumes "listedAmongSeven orders"
      "(\<forall> x. listedAmongSeven x \<longrightarrow> sacrament x)"
  shows "sacrament orders"
  using assms by blast

lemma the_ability_to_distribute_other_sacraments_is_a_reason_for_preeminence_under_the_causal_maxim_used_here:
  fixes orders other :: "'e"
    and enablesDistributionOf hasReasonSince :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "enablesDistributionOf orders other"
      "(\<forall> x y. enablesDistributionOf x y \<longrightarrow> hasReasonSince x y)"
  shows "hasReasonSince orders other"
  using assms by blast

lemma what_the_name_expresses_can_be_narrower_than_what_is_required_for_conferral:
  fixes order :: "'e"
    and namesMaterial usesMaterial :: "'e \<Rightarrow> bool"
  assumes "\<not> namesMaterial order"
      "usesMaterial order"
  shows "\<not> ((\<forall> x. usesMaterial x \<longrightarrow> namesMaterial x))"
  using assms by blast

lemma human_and_angelic_order_differ_as_to_visible_signs_according_to_the_mode_of_communication:
  fixes humans angels :: "'e"
    and receivesBySign sacredOrder :: "'e \<Rightarrow> bool"
  assumes "sacredOrder humans \<and> sacredOrder angels"
      "receivesBySign humans \<and> \<not> receivesBySign angels"
  shows "\<not> ((\<forall> x y. sacredOrder x \<longrightarrow> sacredOrder y \<longrightarrow> (receivesBySign x \<longleftrightarrow> receivesBySign y)))"
  using assms by blast

lemma a_blessing_without_commission_to_dispense_sacraments_does_not_meet_the_ordination_specific_criterion:
  fixes royalBlessing :: "'e"
    and blessing commissionsDispensation sacramentalOrdination :: "'e \<Rightarrow> bool"
  assumes "blessing royalBlessing \<and> \<not> commissionsDispensation royalBlessing"
      "(\<forall> x. sacramentalOrdination x \<longrightarrow> commissionsDispensation x)"
  shows "(\<exists> x. blessing x \<and> \<not> sacramentalOrdination x)"
  using assms by blast

end
