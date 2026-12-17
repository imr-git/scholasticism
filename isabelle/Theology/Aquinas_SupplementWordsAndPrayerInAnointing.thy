theory Aquinas_SupplementWordsAndPrayerInAnointing
  imports Aquinas_SupplementTheMatterOfAnointing
begin

lemma failure_to_find_a_transmitted_institution_of_the_form_excludes_it_only_under_a_transmission_and_evidence_rule:
  fixes rite :: "'e"
    and hasForm formFromFounder writtenWitness :: "'e \<Rightarrow> bool"
  assumes "\<not> writtenWitness rite"
      "(\<forall> x. hasForm x \<longrightarrow> formFromFounder x)"
      "(\<forall> x. formFromFounder x \<longrightarrow> writtenWitness x)"
  shows "\<not> hasForm rite"
  using assms by blast

lemma variation_of_words_would_exclude_a_common_form_if_fixed_form_required_verbatim_identity:
  fixes first second :: "'e"
    and wording :: "'e \<Rightarrow> 'f"
    and hasForm :: "bool"
  assumes "wording first \<noteq> wording second"
      "hasForm \<longrightarrow> (\<forall> x y. wording x = wording y)"
  shows "\<not> hasForm"
  using assms by blast

lemma a_prior_blessing_displaces_the_words_only_if_their_sole_function_is_to_give_the_matter_a_first_blessing:
  fixes oil :: "'e"
    and preconsecrated needsFirstBlessing needsWords :: "'e \<Rightarrow> bool"
  assumes "preconsecrated oil"
      "(\<forall> x. preconsecrated x \<longrightarrow> \<not> needsFirstBlessing x)"
      "(\<forall> x. needsWords x \<longrightarrow> needsFirstBlessing x)"
  shows "\<not> needsWords oil"
  using assms by blast

lemma lombards_rule_on_things_and_words_supplies_a_verbal_form_for_this_sacrament:
  fixes rite :: "'e"
    and newSacrament verbalConstituent verbalForm :: "'e \<Rightarrow> bool"
  assumes "newSacrament rite"
      "(\<forall> x. newSacrament x \<longrightarrow> verbalConstituent x)"
      "(\<forall> x. verbalConstituent x \<longrightarrow> verbalForm x)"
  shows "verbalForm rite"
  using assms by blast

lemma church_practice_provides_a_witness_to_the_use_of_words_in_anointing:
  fixes church :: "'e"
    and words :: "'f"
    and usesAtAnointing :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "usesAtAnointing church words"
  shows "\<not> ((\<forall> x y. \<not> usesAtAnointing x y))"
  using assms by blast

lemma apostolic_transmission_can_supply_to_the_church_a_form_not_explicit_in_scripture:
  fixes form :: "'e"
    and receivedFromLord handedOnByApostles explicitlyInScripture knownInChurch :: "'e \<Rightarrow> bool"
  assumes "receivedFromLord form"
      "handedOnByApostles form"
      "\<not> explicitlyInScripture form"
      "(\<forall> x. receivedFromLord x \<longrightarrow> handedOnByApostles x \<longrightarrow> knownInChurch x)"
  shows "knownInChurch form \<and> \<not> explicitlyInScripture form"
  using assms by blast

datatype anointing_utterance = PetitionAlone | PrefaceAlone | PrefaceThenPetition
fun contains_anointing_petition where
  "contains_anointing_petition PetitionAlone = True" |
  "contains_anointing_petition PrefaceAlone = False" |
  "contains_anointing_petition PrefaceThenPetition = True"
fun includes_anointing_preface where
  "includes_anointing_preface PetitionAlone = False" |
  "includes_anointing_preface PrefaceAlone = True" |
  "includes_anointing_preface PrefaceThenPetition = True"

lemma retaining_the_petition_allows_variation_in_the_preliminary_formula:
  "(contains_anointing_petition u \<longleftrightarrow> u = PetitionAlone \<or> u = PrefaceThenPetition) \<and>
   (\<exists>x y. x \<noteq> y \<and> contains_anointing_petition x \<and> contains_anointing_petition y \<and>
       includes_anointing_preface x \<noteq> includes_anointing_preface y)"
proof
  show "contains_anointing_petition u \<longleftrightarrow> u = PetitionAlone \<or> u = PrefaceThenPetition"
    by (cases u) simp_all
  show "\<exists>x y. x \<noteq> y \<and> contains_anointing_petition x \<and> contains_anointing_petition y \<and>
       includes_anointing_preface x \<noteq> includes_anointing_preface y"
    by (intro exI[of _ PetitionAlone] exI[of _ PrefaceThenPetition]) simp
qed

lemma the_two_blessings_of_baptism_supply_the_parallel_between_material_preparation_and_actual_use:
  fixes baptism anointing :: "'e"
    and matterAlreadyBlessed wordsInUse :: "'e \<Rightarrow> bool"
  assumes "matterAlreadyBlessed baptism \<and> wordsInUse baptism"
      "matterAlreadyBlessed anointing \<and> wordsInUse anointing"
  shows "\<not> ((\<forall> x. matterAlreadyBlessed x \<longrightarrow> \<not> wordsInUse x)) \<and> wordsInUse anointing"
  using assms by blast

lemma a_certain_effect_entails_an_indicative_only_if_petition_cannot_express_that_certainty:
  fixes rite :: "'e"
    and certainEffect mustExpressCertainty requiresIndicative :: "'e \<Rightarrow> bool"
  assumes "certainEffect rite"
      "(\<forall> x. certainEffect x \<longrightarrow> mustExpressCertainty x)"
      "(\<forall> x. mustExpressCertainty x \<longrightarrow> requiresIndicative x)"
  shows "requiresIndicative rite"
  using assms by blast

lemma the_need_to_express_ministerial_intention_entails_an_indicative_only_under_an_exclusive_theory_of_expression:
  fixes words :: "'e"
    and mustConveyIntention indicative :: "'e \<Rightarrow> bool"
  assumes "mustConveyIntention words"
      "(\<forall> x. mustConveyIntention x \<longrightarrow> indicative x)"
  shows "indicative words"
  using assms by blast

lemma the_presence_of_a_preliminary_indicative_cannot_establish_its_universality_without_an_extra_uniformity_rule:
  fixes localChurch :: "'e"
    and usesIndicative :: "'e \<Rightarrow> bool"
  assumes "usesIndicative localChurch"
      "(\<forall> x y. usesIndicative x \<longrightarrow> usesIndicative y)"
  shows "(\<forall> y. usesIndicative y)"
  using assms by blast

lemma a_formula_omitted_by_a_church_fails_the_universal_practice_test_for_essential_words:
  fixes church :: "'e"
    and indicative petition :: "'f"
    and usedBy :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and essentialWords :: "'f \<Rightarrow> bool"
  assumes "\<not> usedBy indicative church"
      "(\<forall> x. usedBy petition x)"
      "(\<forall> f. essentialWords f \<longrightarrow> (\<forall> x. usedBy f x))"
  shows "\<not> essentialWords indicative \<and> usedBy petition church"
  using assms by blast

lemma attribution_of_effect_to_the_prayer_identifies_it_as_form_under_the_contrarys_principle:
  fixes prayer :: "'e"
    and bearsEfficacy isForm :: "'e \<Rightarrow> bool"
  assumes "bearsEfficacy prayer"
      "(\<forall> x. bearsEfficacy x \<longrightarrow> isForm x)"
  shows "isForm prayer"
  using assms by blast

lemma an_insincere_recipient_who_intends_to_receive_the_rite_blocks_a_guarantee_from_intention_alone:
  fixes person :: "'e"
    and intendsReceipt insincere obtainsEffect :: "'e \<Rightarrow> bool"
  assumes "intendsReceipt person"
      "insincere person"
      "(\<forall> x. insincere x \<longrightarrow> \<not> obtainsEffect x)"
  shows "\<not> ((\<forall> x. intendsReceipt x \<longrightarrow> obtainsEffect x))"
  using assms by blast

lemma naming_the_act_in_the_petition_can_specify_the_ministers_intention_without_a_first_person_declaration:
  fixes prayer :: "'e"
    and refersToPresentAnointing conveysIntention indicative :: "'e \<Rightarrow> bool"
  assumes "refersToPresentAnointing prayer"
      "\<not> indicative prayer"
      "(\<forall> x. refersToPresentAnointing x \<longrightarrow> conveysIntention x)"
  shows "(\<exists> x. conveysIntention x \<and> \<not> indicative x)"
  using assms by blast

lemma a_preface_can_prepare_the_ministers_intention_without_being_the_constitutive_petition:
  fixes preface prayer :: "'e"
    and preparesIntention containsPetition :: "'e \<Rightarrow> bool"
  assumes "preparesIntention preface"
      "\<not> containsPetition preface \<and> containsPetition prayer"
  shows "preface \<noteq> prayer \<and> preparesIntention preface"
  using assms by metis

lemma a_rule_demanding_an_explicit_material_name_would_rule_out_a_formula_identifying_the_matter_by_its_act:
  fixes prayer :: "'e"
    and explicitlyNamesMatter fitForm :: "'e \<Rightarrow> bool"
  assumes "\<not> explicitlyNamesMatter prayer"
      "(\<forall> x. fitForm x \<longrightarrow> explicitlyNamesMatter x)"
  shows "\<not> fitForm prayer"
  using assms by blast

lemma common_dependence_on_mercy_would_impose_common_wording_only_under_a_rule_equating_source_with_expression:
  fixes other anointing :: "'e"
    and byMercy namesMercy :: "'e \<Rightarrow> bool"
  assumes "byMercy other \<and> byMercy anointing"
      "\<not> namesMercy other"
      "(\<forall> x y. byMercy x \<longrightarrow> byMercy y \<longrightarrow> (namesMercy x \<longleftrightarrow> namesMercy y))"
  shows "\<not> namesMercy anointing"
  using assms by blast

lemma the_omission_of_bodily_healing_counts_against_the_prayer_only_if_every_possible_effect_requires_expression:
  fixes bodilyHealing :: "'e"
    and possibleEffect namedInPrayer :: "'e \<Rightarrow> bool"
  assumes "possibleEffect bodilyHealing"
      "\<not> namedInPrayer bodilyHealing"
  shows "\<not> ((\<forall> x. possibleEffect x \<longrightarrow> namedInPrayer x))"
  using assms by blast

lemma inference_from_the_named_act_to_the_material_can_differ_between_two_sacramental_forms:
  fixes anointing confirmation :: "'e"
    and identifiesMatterByAct :: "'e \<Rightarrow> bool"
  assumes "identifiesMatterByAct anointing"
      "\<not> identifiesMatterByAct confirmation"
  shows "anointing \<noteq> confirmation \<and> \<not> ((\<forall> x. identifiesMatterByAct x))"
  using assms by metis

lemma the_recipients_specific_condition_can_make_mercy_an_appropriate_theme_in_this_form:
  fixes sickPerson :: "'e"
    and inMisery fittingToNameMercy :: "'e \<Rightarrow> bool"
  assumes "inMisery sickPerson"
      "(\<forall> x. inMisery x \<longrightarrow> fittingToNameMercy x)"
  shows "(\<exists> x. inMisery x \<and> fittingToNameMercy x)"
  using assms by blast

lemma an_effect_that_can_fail_without_an_obstacle_is_outside_the_rule_for_naming_the_regular_principal_effect:
  fixes patient :: "'e"
    and health :: "'f"
    and unobstructed :: "'e \<Rightarrow> bool"
    and receives :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and requiredByPrincipalEffectRule :: "'f \<Rightarrow> bool"
  assumes "unobstructed patient"
      "\<not> receives patient health"
      "(\<forall> e. requiredByPrincipalEffectRule e \<longrightarrow> (\<forall> x. unobstructed x \<longrightarrow> receives x e))"
  shows "\<not> requiredByPrincipalEffectRule health"
  using assms by blast

end
