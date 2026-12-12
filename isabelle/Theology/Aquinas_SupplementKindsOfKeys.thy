theory Aquinas_SupplementKindsOfKeys
  imports Aquinas_SupplementBindingAndDiscretion
begin

lemma calling_both_offices_priesthoods_yields_a_common_key_only_if_the_rule_applies_to_every_priesthood:
  fixes leviticalPriest :: "'e"
    and ordained hasKey :: "'e \<Rightarrow> bool"
  assumes "ordained leviticalPriest"
      "(\<forall> x. ordained x \<longrightarrow> hasKey x)"
  shows "hasKey leviticalPriest"
  using assms by blast

lemma authority_to_discern_and_judge_yields_a_heavenly_key_only_if_its_object_is_irrelevant:
  fixes levite :: "'e"
    and discerns judges hasKeyOfHeaven :: "'e \<Rightarrow> bool"
  assumes "discerns levite \<and> judges levite"
      "(\<forall> x. discerns x \<longrightarrow> judges x \<longrightarrow> hasKeyOfHeaven x)"
  shows "hasKeyOfHeaven levite"
  using assms by blast

lemma distinction_from_royal_power_yields_spiritual_power_but_a_key_needs_a_further_classification:
  fixes priest :: "'e"
    and temporal spiritual hasKey :: "'e \<Rightarrow> bool"
  assumes "temporal priest \<or> spiritual priest"
      "\<not> temporal priest"
      "(\<forall> x. spiritual x \<longrightarrow> hasKey x)"
  shows "spiritual priest \<and> hasKey priest"
  using assms by blast

lemma inability_to_open_the_kingdom_before_the_passion_excludes_the_key_defined_by_that_opening:
  fixes earlierPriest :: "'e"
    and canOpenHeaven bearsHeavenlyKey :: "'e \<Rightarrow> bool"
  assumes "\<not> canOpenHeaven earlierPriest"
      "(\<forall> x. bearsHeavenlyKey x \<longrightarrow> canOpenHeaven x)"
  shows "\<not> bearsHeavenlyKey earlierPriest"
  using assms by blast

lemma a_rite_that_does_not_confer_grace_cannot_open_heaven_by_conferring_it:
  fixes formerRite :: "'e"
    and confersGrace opensHeaven :: "'e \<Rightarrow> bool"
  assumes "\<not> confersGrace formerRite"
      "(\<forall> x. opensHeaven x \<longrightarrow> confersGrace x)"
  shows "\<not> opensHeaven formerRite"
  using assms by blast

lemma earthly_tabernacle_access_can_belong_to_a_priest_whose_order_does_not_introduce_into_heaven:
  fixes levite :: "'e"
    and opensTabernacle introducesIntoHeaven hasHeavenlyKey :: "'e \<Rightarrow> bool"
  assumes "opensTabernacle levite"
      "\<not> introducesIntoHeaven levite"
      "(\<forall> x. hasHeavenlyKey x \<longrightarrow> introducesIntoHeaven x)"
  shows "opensTabernacle levite \<and> \<not> hasHeavenlyKey levite"
  using assms by blast

lemma discerning_admission_to_a_figure_does_not_entail_judicial_admission_to_its_referent:
  fixes judge :: "'e"
    and figure reality :: "'f"
    and judgesAdmission :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "judgesAdmission judge figure"
      "\<not> judgesAdmission judge reality"
  shows "figure \<noteq> reality"
  using assms by metis

lemma removing_ritual_irregularity_need_not_remove_the_fault_of_the_person_admitted:
  fixes rite :: "'e"
    and candidate :: "'f"
    and removesIrregularity removesFault :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "removesIrregularity rite candidate"
      "\<not> removesFault rite candidate"
  shows "\<not> ((\<forall> r x. removesIrregularity r x \<longrightarrow> removesFault r x))"
  using assms by blast

lemma lack_of_an_impressed_character_excludes_christ_only_if_every_key_is_derived:
  fixes christ :: "'e"
    and bearsCharacter hasKey :: "'e \<Rightarrow> bool"
  assumes "\<not> bearsCharacter christ"
      "(\<forall> x. hasKey x \<longrightarrow> bearsCharacter x)"
  shows "\<not> hasKey christ"
  using assms by blast

lemma independence_from_sacramental_instruments_excludes_a_need_for_an_instrumental_key:
  fixes christ :: "'e"
    and canActWithoutSacraments needsSacramentalKey :: "'e \<Rightarrow> bool"
  assumes "canActWithoutSacraments christ"
      "(\<forall> x. needsSacramentalKey x \<longrightarrow> \<not> canActWithoutSacraments x)"
  shows "\<not> needsSacramentalKey christ"
  using assms by blast

lemma the_key_of_david_supplies_a_christological_instance_of_holding_a_key:
  fixes christ :: "'e"
    and bearsDavidsKey bearsKey :: "'e \<Rightarrow> bool"
  assumes "bearsDavidsKey christ"
      "(\<forall> x. bearsDavidsKey x \<longrightarrow> bearsKey x)"
  shows "(\<exists> x. bearsKey x)"
  using assms by blast

lemma derivation_from_christ_distinguishes_a_ministers_character_from_the_principal_power_in_christ:
  fixes christ minister :: "'e"
    and receivedFromChrist :: "'e \<Rightarrow> bool"
  assumes "receivedFromChrist minister"
      "\<not> receivedFromChrist christ"
  shows "minister \<noteq> christ"
  using assms by metis

lemma being_the_source_of_a_sacramental_key_does_not_require_holding_another_instrumental_key:
  fixes christ :: "'e"
    and sourceOfSacramentalKey hasInstrumentalKey :: "'e \<Rightarrow> bool"
  assumes "sourceOfSacramentalKey christ"
      "\<not> hasInstrumentalKey christ"
  shows "\<not> ((\<forall> x. sourceOfSacramentalKey x \<longrightarrow> hasInstrumentalKey x))"
  using assms by blast

lemma a_doorkeeper_fits_the_wording_of_reception_and_exclusion_while_falling_outside_priestly_order:
  fixes porter :: "'e"
    and admits excludes holdsPriestlyOrder :: "'e \<Rightarrow> bool"
  assumes "admits porter \<and> excludes porter"
      "\<not> holdsPriestlyOrder porter"
  shows "\<not> ((\<forall> x. admits x \<longrightarrow> excludes x \<longrightarrow> holdsPriestlyOrder x))"
  using assms by blast

lemma royal_anointing_is_a_counterexample_to_an_unqualified_inference_from_anointing_to_priesthood:
  fixes king :: "'e"
    and anointed governsFaithful priest :: "'e \<Rightarrow> bool"
  assumes "anointed king \<and> governsFaithful king"
      "\<not> priest king"
  shows "\<not> ((\<forall> x. anointed x \<longrightarrow> governsFaithful x \<longrightarrow> priest x))"
  using assms by blast

lemma a_chapter_can_supply_a_collective_subject_of_excommunication:
  fixes cathedralChapter :: "'e"
    and collective canExcommunicate individualPriest :: "'e \<Rightarrow> bool"
  assumes "collective cathedralChapter"
      "canExcommunicate cathedralChapter"
      "\<not> individualPriest cathedralChapter"
  shows "(\<exists> x. collective x \<and> canExcommunicate x \<and> \<not> individualPriest x)"
  using assms by blast

lemma the_abbess_case_distinguishes_exercise_of_correction_from_priestly_order:
  fixes abbess :: "'e"
    and correctsReligious holdsPriestlyOrder :: "'e \<Rightarrow> bool"
  assumes "correctsReligious abbess"
      "\<not> holdsPriestlyOrder abbess"
  shows "\<not> ((\<forall> x. correctsReligious x \<longrightarrow> holdsPriestlyOrder x))"
  using assms by blast

lemma the_ambrosian_reservation_applies_to_one_sense_of_binding_and_loosening:
  fixes minister :: "'e"
    and sacramentallyBindsAndLooses priest :: "'e \<Rightarrow> bool"
  assumes "sacramentallyBindsAndLooses minister"
      "(\<forall> x. sacramentallyBindsAndLooses x \<longrightarrow> priest x)"
  shows "priest minister"
  using assms by blast

lemma the_mediation_of_the_priesthood_applies_to_the_keys_under_the_hebrews_reading:
  fixes minister :: "'e"
    and holdsSacramentalKey priestlyMediator appointedToOffer :: "'e \<Rightarrow> bool"
  assumes "holdsSacramentalKey minister"
      "(\<forall> x. holdsSacramentalKey x \<longrightarrow> priestlyMediator x)"
      "(\<forall> x. priestlyMediator x \<longrightarrow> appointedToOffer x)"
  shows "appointedToOffer minister"
  using assms by blast

lemma executing_a_priests_judgment_can_secure_admission_without_independent_judicial_authority:
  fixes porter priest :: "'e"
    and caseAtDoor :: "'f"
    and executesJudgmentOf :: "'e \<Rightarrow> 'e \<Rightarrow> 'f \<Rightarrow> bool"
    and independentlyJudges :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "executesJudgmentOf porter priest caseAtDoor"
      "\<not> independentlyJudges porter caseAtDoor"
  shows "\<not> ((\<forall> x y c. executesJudgmentOf x y c \<longrightarrow> independentlyJudges x c))"
  using assms by blast

lemma a_divinely_derived_temporal_authority_can_exist_without_sacramental_order:
  fixes king :: "'e"
    and authorityFromGod temporal spiritualOrder :: "'e \<Rightarrow> bool"
  assumes "authorityFromGod king"
      "temporal king"
      "\<not> spiritualOrder king"
  shows "(\<exists> x. authorityFromGod x \<and> temporal x \<and> \<not> spiritualOrder x)"
  using assms by blast

lemma a_collegial_jurisdiction_is_compatible_with_absence_of_collective_ordination:
  fixes cathedralChapter :: "'e"
    and holdsExternalJurisdiction collectivelyOrdained canExcommunicate :: "'e \<Rightarrow> bool"
  assumes "holdsExternalJurisdiction cathedralChapter"
      "\<not> collectivelyOrdained cathedralChapter"
      "(\<forall> x. holdsExternalJurisdiction x \<longrightarrow> canExcommunicate x)"
  shows "canExcommunicate cathedralChapter \<and> \<not> collectivelyOrdained cathedralChapter"
  using assms by blast

lemma a_delegated_use_of_correction_can_be_distinguished_from_the_titles_excluded_by_the_medieval_reply:
  fixes abbess :: "'e"
    and commissionedToCorrect holdsOrder holdsJurisdiction :: "'e \<Rightarrow> bool"
  assumes "commissionedToCorrect abbess"
      "\<not> holdsOrder abbess \<and> \<not> holdsJurisdiction abbess"
  shows "\<not> ((\<forall> x. commissionedToCorrect x \<longrightarrow> holdsOrder x \<or> holdsJurisdiction x))"
  using assms by blast

end
