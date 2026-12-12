theory Aquinas_SupplementSignsOfThePriestlyAct
  imports Aquinas_SupplementSacredGradesAndSubsidiaryActs
begin

lemma the_anointing_in_confirmation_transfers_its_character_effect_to_orders_only_if_the_common_action_has_the_same_function:
  fixes confirmation ordination :: "'e"
    and includesUnction characterAtUnction :: "'e \<Rightarrow> bool"
  assumes "includesUnction confirmation \<and> includesUnction ordination"
      "characterAtUnction confirmation"
      "(\<forall> x y. includesUnction x \<longrightarrow> includesUnction y \<longrightarrow> characterAtUnction x \<longrightarrow> characterAtUnction y)"
  shows "characterAtUnction ordination"
  using assms by blast

lemma reading_johns_gift_of_the_spirit_as_the_entire_priesthood_would_identify_it_with_the_imposition_of_hands_only_by_a_further_liturgical_premise:
  fixes ordination :: "'e"
    and entirePowerInGiftOfSpirit characterAtHands :: "'e \<Rightarrow> bool"
  assumes "entirePowerInGiftOfSpirit ordination"
      "(\<forall> x. entirePowerInGiftOfSpirit x \<longrightarrow> characterAtHands x)"
  shows "characterAtHands ordination"
  using assms by blast

lemma a_blessing_sufficient_for_vestments_is_sufficient_for_ordinands_only_if_the_two_consecrations_share_the_same_end:
  fixes vestment ordinand :: "'e"
    and dedicatedToWorship blessingAloneSuffices :: "'e \<Rightarrow> bool"
  assumes "dedicatedToWorship vestment \<and> dedicatedToWorship ordinand"
      "blessingAloneSuffices vestment"
      "(\<forall> x y. dedicatedToWorship x \<longrightarrow> dedicatedToWorship y \<longrightarrow> blessingAloneSuffices x \<longrightarrow> blessingAloneSuffices y)"
  shows "blessingAloneSuffices ordinand"
  using assms by blast

lemma two_deliveries_would_give_two_characters_only_under_a_one_to_one_rule_between_delivered_items_and_marks:
  fixes chalice vestment :: "'e"
    and markOf :: "'e \<Rightarrow> 'f"
  assumes "chalice \<noteq> vestment"
      "(\<forall> x y. markOf x = markOf y \<longrightarrow> x = y)"
  shows "markOf chalice \<noteq> markOf vestment"
  using assms by blast

lemma the_possession_of_a_common_vessel_would_measure_ordinal_proximity_only_if_the_vessels_alone_determined_the_rank:
  fixes priest subdeacon deacon :: "'e"
    and presentedVessel :: "'e \<Rightarrow> 'f"
    and moreLikePriest :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "presentedVessel priest = presentedVessel subdeacon"
      "presentedVessel priest \<noteq> presentedVessel deacon"
      "(\<forall> x y. presentedVessel priest = presentedVessel x \<longrightarrow> presentedVessel priest \<noteq> presentedVessel y \<longrightarrow> moreLikePriest x y)"
  shows "moreLikePriest subdeacon deacon"
  using assms by blast

lemma a_familiar_name_derived_from_a_secondary_act_misidentifies_the_character_bearing_act_if_naming_is_taken_as_decisive:
  fixes candle :: "'e"
    and namesGrade bestMarksPower :: "'e \<Rightarrow> bool"
  assumes "namesGrade candle"
      "(\<forall> x. namesGrade x \<longrightarrow> bestMarksPower x)"
  shows "bestMarksPower candle"
  using assms by blast

lemma the_moment_assigned_to_character_follows_the_conferral_of_the_power_for_the_principal_eucharistic_act:
  fixes delivery :: "'e"
    and givesConsecratingPower confersPriestlyCharacter :: "'e \<Rightarrow> bool"
  assumes "givesConsecratingPower delivery"
      "(\<forall> x. givesConsecratingPower x \<longrightarrow> confersPriestlyCharacter x)"
  shows "confersPriestlyCharacter delivery"
  using assms by blast

lemma confirmation_and_orders_differ_with_respect_to_an_office_over_external_material:
  fixes confirmation priesthood :: "'e"
    and grantsExternalMaterialOffice :: "'e \<Rightarrow> bool"
  assumes "\<not> grantsExternalMaterialOffice confirmation \<and> grantsExternalMaterialOffice priesthood"
  shows "confirmation \<noteq> priesthood"
  using assms by metis

lemma the_supper_and_the_postresurrection_commission_can_mark_distinct_functions_in_the_priestly_office:
  fixes supper resurrection :: "'e"
    and consecration binding :: "'f"
    and grantsAt :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "supper \<noteq> resurrection"
      "grantsAt supper consecration \<and> grantsAt resurrection binding"
      "consecration \<noteq> binding"
  shows "(\<exists> t u x y. t \<noteq> u \<and> x \<noteq> y \<and> grantsAt t x \<and> grantsAt u y)"
  using assms by blast

lemma a_garment_whose_entire_consecration_is_dedication_has_a_different_requirement_from_a_recipient_of_power:
  fixes garment candidate :: "'e"
    and needsOnlyDedication gainsOffice :: "'e \<Rightarrow> bool"
  assumes "needsOnlyDedication garment"
      "gainsOffice candidate"
      "(\<forall> x. gainsOffice x \<longrightarrow> \<not> needsOnlyDedication x)"
  shows "needsOnlyDedication garment \<and> \<not> needsOnlyDedication candidate"
  using assms by blast

lemma a_sign_of_fitness_does_not_confer_character_if_the_constitutive_sign_must_specify_transmitted_power:
  fixes vestment :: "'e"
    and signifiesFitness signifiesPower confersCharacter :: "'e \<Rightarrow> bool"
  assumes "signifiesFitness vestment \<and> \<not> signifiesPower vestment"
      "(\<forall> x. confersCharacter x \<longrightarrow> signifiesPower x)"
  shows "signifiesFitness vestment \<and> \<not> confersCharacter vestment"
  using assms by blast

lemma an_intermediate_grade_can_act_on_the_contents_through_a_vessel_without_the_priests_direct_act_or_the_subdeacons_vessel_only_act:
  fixes priest deacon subdeacon :: "'e"
    and directlyActsOnContents servesContentsInVessel actsOnVessel :: "'e \<Rightarrow> bool"
  assumes "directlyActsOnContents priest"
      "servesContentsInVessel deacon \<and> \<not> directlyActsOnContents deacon"
      "actsOnVessel subdeacon \<and> \<not> servesContentsInVessel subdeacon"
  shows "priest \<noteq> deacon \<and> deacon \<noteq> subdeacon"
  using assms by metis

lemma the_acolytes_principal_work_can_be_assigned_to_the_cruet_while_the_grade_takes_its_common_name_from_the_light:
  fixes cruet candle :: "'e"
    and namesGrade signOfPrincipalAct :: "'e \<Rightarrow> bool"
  assumes "namesGrade candle \<and> \<not> signOfPrincipalAct candle"
      "signOfPrincipalAct cruet"
  shows "\<not> ((\<forall> x. namesGrade x \<longrightarrow> signOfPrincipalAct x)) \<and> signOfPrincipalAct cruet"
  using assms by blast

end
