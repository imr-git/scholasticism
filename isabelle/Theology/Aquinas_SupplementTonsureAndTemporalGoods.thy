theory Aquinas_SupplementTonsureAndTemporalGoods
  imports Aquinas_SupplementDisciplineAndImputation
begin

lemma a_scriptural_threat_attached_to_one_shaving_practice_excludes_clerical_tonsure_only_if_outward_similarity_preserves_its_meaning:
  fixes citedPractice clericalTonsure :: "'e"
    and similar :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and threatened :: "'e \<Rightarrow> bool"
  assumes "threatened citedPractice"
      "similar citedPractice clericalTonsure"
      "(\<forall> x y. similar x y \<longrightarrow> threatened x \<longrightarrow> threatened y)"
  shows "threatened clericalTonsure"
  using assms by blast

lemma a_nazirite_figure_without_divine_ministerial_office_rules_out_the_antitype_only_if_every_feature_of_the_figure_must_agree:
  fixes nazarite cleric :: "'e"
    and figures :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and minister :: "'e \<Rightarrow> bool"
  assumes "figures nazarite cleric"
      "\<not> minister nazarite"
      "(\<forall> x y. figures x y \<longrightarrow> (minister x \<longleftrightarrow> minister y))"
  shows "\<not> minister cleric"
  using assms by blast

lemma complete_removal_follows_if_rejection_of_superfluity_is_the_only_signification_that_the_hair_must_bear:
  fixes rite :: "'e"
    and mustExpressTotalRenunciation mustRemoveAll :: "'e \<Rightarrow> bool"
  assumes "mustExpressTotalRenunciation rite"
      "(\<forall> x. mustExpressTotalRenunciation x \<longrightarrow> mustRemoveAll x)"
  shows "mustRemoveAll rite"
  using assms by blast

lemma the_royal_sign_fits_service_to_god_under_gregorys_interpretation:
  fixes ministry :: "'e"
    and serviceToGod participatesInReigning suitedToCrown :: "'e \<Rightarrow> bool"
  assumes "serviceToGod ministry"
      "(\<forall> x. serviceToGod x \<longrightarrow> participatesInReigning x)"
      "(\<forall> x. participatesInReigning x \<longrightarrow> suitedToCrown x)"
  shows "suitedToCrown ministry"
  using assms by blast

lemma the_unveiled_mind_supplies_a_reason_for_uncovering_the_head_under_the_cited_sign_relation:
  fixes minister :: "'e"
    and requiresUnveiledMind aptToUncover :: "'e \<Rightarrow> bool"
  assumes "requiresUnveiledMind minister"
      "(\<forall> x. requiresUnveiledMind x \<longrightarrow> aptToUncover x)"
  shows "aptToUncover minister"
  using assms by blast

lemma the_prohibition_in_the_idolatrous_case_does_not_cover_every_similar_shaving:
  fixes condemnedAction clericalAction :: "'e"
    and shavesHead servesIdolatry :: "'e \<Rightarrow> bool"
  assumes "shavesHead condemnedAction \<and> shavesHead clericalAction"
      "servesIdolatry condemnedAction \<and> \<not> servesIdolatry clericalAction"
  shows "\<not> ((\<forall> x. shavesHead x \<longrightarrow> servesIdolatry x))"
  using assms by blast

lemma a_shared_sign_of_renunciation_can_coexist_with_a_distinctive_clerical_crown:
  fixes nazarite cleric :: "'e"
    and signifiesRenunciation hasCrown :: "'e \<Rightarrow> bool"
  assumes "signifiesRenunciation nazarite \<and> signifiesRenunciation cleric"
      "\<not> hasCrown nazarite \<and> hasCrown cleric"
  shows "\<not> ((\<forall> x y. signifiesRenunciation x \<longrightarrow> signifiesRenunciation y \<longrightarrow> (hasCrown x \<longleftrightarrow> hasCrown y)))"
  using assms by blast

lemma the_need_to_represent_royal_dignity_excludes_complete_shaving_under_the_crown_requirement:
  fixes rite :: "'e"
    and needsCrown allRemoved :: "'e \<Rightarrow> bool"
  assumes "needsCrown rite"
      "(\<forall> x. allRemoved x \<longrightarrow> \<not> needsCrown x)"
  shows "\<not> allRemoved rite"
  using assms by blast

lemma inferring_a_character_from_the_exterior_tonsure_needs_the_intermediate_claim_that_every_inward_signified_is_a_power:
  fixes tonsure :: "'e"
    and inwardMeaning confersSpiritualPower imprintsCharacter :: "'e \<Rightarrow> bool"
  assumes "inwardMeaning tonsure"
      "(\<forall> x. inwardMeaning x \<longrightarrow> confersSpiritualPower x)"
      "(\<forall> x. confersSpiritualPower x \<longrightarrow> imprintsCharacter x)"
  shows "imprintsCharacter tonsure"
  using assms by blast

lemma episcopal_administration_alone_cannot_distinguish_a_character_giving_rite_from_a_preparatory_appointment:
  fixes orders tonsure :: "'e"
    and bishopAdministers givesCharacter :: "'e \<Rightarrow> bool"
  assumes "bishopAdministers orders \<and> bishopAdministers tonsure"
      "givesCharacter orders"
      "(\<forall> x y. bishopAdministers x \<longrightarrow> bishopAdministers y \<longrightarrow> givesCharacter x \<longrightarrow> givesCharacter y)"
  shows "givesCharacter tonsure"
  using assms by blast

lemma a_clerical_grade_of_dignity_entails_sacramental_order_only_if_every_distinction_of_status_is_an_ordinal_power:
  fixes cleric :: "'e"
    and distinctStatus addedPower holdsOrder :: "'e \<Rightarrow> bool"
  assumes "distinctStatus cleric"
      "(\<forall> x. distinctStatus x \<longrightarrow> addedPower x)"
      "(\<forall> x. addedPower x \<longrightarrow> holdsOrder x)"
  shows "holdsOrder cleric"
  using assms by blast

lemma a_tonsure_performed_outside_mass_fails_a_condition_assigned_to_every_conferral_of_orders:
  fixes performance :: "'e"
    and atMass confersOrder :: "'e \<Rightarrow> bool"
  assumes "\<not> atMass performance"
      "(\<forall> x. confersOrder x \<longrightarrow> atMass x)"
  shows "\<not> confersOrder performance"
  using assms by blast

lemma silence_about_a_specific_power_distinguishes_tonsure_under_the_rule_for_ordination_words:
  fixes tonsure :: "'e"
    and namesPower givesOrder :: "'e \<Rightarrow> bool"
  assumes "\<not> namesPower tonsure"
      "(\<forall> x. givesOrder x \<longrightarrow> namesPower x)"
  shows "\<not> givesOrder tonsure"
  using assms by blast

lemma an_inward_reality_signified_without_communication_of_a_special_power_fails_to_entail_character:
  fixes sign :: "'e"
    and inwardMeaning specialPower givesCharacter :: "'e \<Rightarrow> bool"
  assumes "inwardMeaning sign"
      "\<not> specialPower sign"
      "(\<forall> x. givesCharacter x \<longrightarrow> specialPower x)"
  shows "inwardMeaning sign \<and> \<not> givesCharacter sign"
  using assms by blast

lemma the_bishop_can_assign_to_worship_an_item_or_person_without_conferring_a_grade_of_orders:
  fixes vestment :: "'e"
    and assignedByBishop receivesOrder :: "'e \<Rightarrow> bool"
  assumes "assignedByBishop vestment"
      "\<not> receivesOrder vestment"
  shows "\<not> ((\<forall> x. assignedByBishop x \<longrightarrow> receivesOrder x))"
  using assms by blast

lemma a_distinction_of_status_without_increase_of_specific_power_fails_to_establish_sacramental_order:
  fixes cleric :: "'e"
    and statusAboveLay higherPower receivesOrder :: "'e \<Rightarrow> bool"
  assumes "statusAboveLay cleric \<and> \<not> higherPower cleric"
      "(\<forall> x. receivesOrder x \<longrightarrow> higherPower x)"
  shows "statusAboveLay cleric \<and> \<not> receivesOrder cleric"
  using assms by blast

lemma choosing_the_lord_as_portion_excludes_property_only_if_ownership_is_itself_a_second_ultimate_end:
  fixes cleric :: "'e"
    and choosesLord ownsGoods dividesUltimateEnd :: "'e \<Rightarrow> bool"
  assumes "choosesLord cleric"
      "(\<forall> x. choosesLord x \<longrightarrow> \<not> dividesUltimateEnd x)"
      "(\<forall> x. ownsGoods x \<longrightarrow> dividesUltimateEnd x)"
  shows "\<not> ownsGoods cleric"
  using assms by blast

lemma the_levites_lack_of_a_tribal_allotment_implies_no_personal_inheritance_only_if_the_two_entitlements_coincide:
  fixes levi :: "'e"
    and tribalTerritory ownsPatrimony :: "'e \<Rightarrow> bool"
  assumes "\<not> tribalTerritory levi"
      "(\<forall> x. ownsPatrimony x \<longrightarrow> tribalTerritory x)"
  shows "\<not> ownsPatrimony levi"
  using assms by blast

lemma an_obligation_of_support_excludes_private_goods_only_if_it_applies_to_every_cleric_and_is_exclusive:
  fixes cleric :: "'e"
    and dependentOnStipend hasPatrimony :: "'e \<Rightarrow> bool"
  assumes "dependentOnStipend cleric"
      "(\<forall> x. dependentOnStipend x \<longrightarrow> \<not> hasPatrimony x)"
  shows "\<not> hasPatrimony cleric"
  using assms by blast

lemma jeremiahs_priestly_line_and_inherited_property_give_a_counterexample_to_a_universal_property_ban:
  fixes jeremiah :: "'e"
    and priestlyLine possessesInheritance :: "'e \<Rightarrow> bool"
  assumes "priestlyLine jeremiah"
      "possessesInheritance jeremiah"
  shows "\<not> ((\<forall> x. priestlyLine x \<longrightarrow> \<not> possessesInheritance x))"
  using assms by blast

lemma a_secular_cleric_may_differ_from_a_religious_in_respect_of_a_vow_of_poverty:
  fixes religious secular :: "'e"
    and boundToRenounce :: "'e \<Rightarrow> bool"
  assumes "boundToRenounce religious"
      "\<not> boundToRenounce secular"
  shows "\<not> ((\<forall> x y. boundToRenounce x \<longrightarrow> boundToRenounce y))"
  using assms by blast

lemma property_can_be_possessed_without_being_chosen_as_an_equal_ultimate_end:
  fixes cleric :: "'e"
    and possessesGoods choosesGoodsAsEqualEnd worshipUndisturbed :: "'e \<Rightarrow> bool"
  assumes "possessesGoods cleric \<and> \<not> choosesGoodsAsEqualEnd cleric"
      "worshipUndisturbed cleric"
  shows "\<not> ((\<forall> x. possessesGoods x \<longrightarrow> choosesGoodsAsEqualEnd x)) \<and> worshipUndisturbed cleric"
  using assms by blast

lemma dispersed_levitical_inheritance_is_consistent_with_the_absence_of_one_tribal_territory:
  fixes levites :: "'e"
    and paternalInheritance oneTribalTerritory :: "'e \<Rightarrow> bool"
  assumes "paternalInheritance levites"
      "\<not> oneTribalTerritory levites"
  shows "\<not> ((\<forall> x. paternalInheritance x \<longrightarrow> oneTribalTerritory x))"
  using assms by blast

lemma the_promoting_bishops_support_obligation_is_restricted_to_need_while_the_clerics_service_obligation_remains:
  fixes needy providedFor :: "'e"
    and isNeedy promoted :: "'e \<Rightarrow> bool"
    and bishopOwesSupport owesService :: "'e \<Rightarrow> bool"
  assumes "isNeedy needy \<and> \<not> isNeedy providedFor"
      "promoted needy \<and> promoted providedFor"
      "(\<forall> x. promoted x \<longrightarrow> (bishopOwesSupport x \<longleftrightarrow> isNeedy x))"
      "(\<forall> x. promoted x \<longrightarrow> owesService x)"
  shows "bishopOwesSupport needy \<and> \<not> bishopOwesSupport providedFor \<and> owesService providedFor"
  using assms by blast

end
