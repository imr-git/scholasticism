theory Aquinas_TertiaConfirmationAndEucharist
  imports Aquinas_TertiaBaptismalReception
begin

lemma growth_and_regeneration_supply_different_sacramental_ends:
  fixes baptism confirmation :: "'e"
    and birth maturity :: "'f"
    and endOf :: "'e \<Rightarrow> 'f"
  assumes "endOf baptism = birth"
      "endOf confirmation = maturity"
      "birth \<noteq> maturity"
  shows "baptism \<noteq> confirmation"
  using assms by metis

lemma oil_and_balsam_signify_different_features_of_spiritual_maturity:
  fixes oil balsam chrism :: "'e"
    and contributesTo :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and signifiesAbundance signifiesFragrance :: "'e \<Rightarrow> bool"
  assumes "contributesTo oil chrism"
      "signifiesAbundance oil"
      "contributesTo balsam chrism"
      "signifiesFragrance balsam"
  shows "((\<exists> x. contributesTo x chrism \<and> signifiesAbundance x)) \<and> ((\<exists> y. contributesTo y chrism \<and> signifiesFragrance y))"
  using assms by blast

lemma a_material_whose_sanctification_is_mediated_requires_preparation_before_use:
  fixes chrism :: "'e"
    and requiresPriorBlessing readyForUse alreadyBlessed :: "'e \<Rightarrow> bool"
  assumes "requiresPriorBlessing chrism"
      "(\<forall> x. requiresPriorBlessing x \<longrightarrow> readyForUse x \<longrightarrow> alreadyBlessed x)"
      "\<not> alreadyBlessed chrism"
  shows "\<not> readyForUse chrism"
  using assms by blast

lemma the_form_of_confirmation_designates_the_source_the_recipient_and_the_sign:
  fixes form :: "'e"
    and invokesTrinity strengthensRecipient marksWithCross :: "'e \<Rightarrow> bool"
  assumes "invokesTrinity form"
      "strengthensRecipient form"
      "marksWithCross form"
  shows "(\<exists> x. invokesTrinity x \<and> strengthensRecipient x \<and> marksWithCross x)"
  using assms by blast

lemma a_power_for_public_confession_has_the_required_character_of_a_cultic_office:
  fixes faithful :: "'e"
    and publiclyConfesses deputedForCult marked :: "'e \<Rightarrow> bool"
  assumes "publiclyConfesses faithful"
      "(\<forall> x. publiclyConfesses x \<longrightarrow> deputedForCult x)"
      "(\<forall> x. deputedForCult x \<longrightarrow> marked x)"
  shows "marked faithful"
  using assms by blast

lemma spiritual_maturity_presupposes_prior_spiritual_birth:
  fixes person :: "'e"
    and confirmed baptized :: "'e \<Rightarrow> bool"
  assumes "(\<forall> x. confirmed x \<longrightarrow> baptized x)"
      "\<not> baptized person"
  shows "\<not> confirmed person"
  using assms by blast

lemma the_sending_of_the_spirit_entails_sanctifying_grace_on_the_stated_account:
  fixes recipient :: "'e"
    and receivesSpiritToStrengthen hasSanctifyingGrace :: "'e \<Rightarrow> bool"
  assumes "receivesSpiritToStrengthen recipient"
      "(\<forall> x. receivesSpiritToStrengthen x \<longrightarrow> hasSanctifyingGrace x)"
  shows "hasSanctifyingGrace recipient"
  using assms by blast

lemma bodily_childhood_does_not_logically_exclude_spiritual_maturity:
  fixes child :: "'e"
    and physicallyMature spirituallyMature :: "'e \<Rightarrow> bool"
  assumes "\<not> physicallyMature child"
      "spirituallyMature child"
  shows "\<not> ((\<forall> x. spirituallyMature x \<longrightarrow> physicallyMature x))"
  using assms by blast

lemma a_visible_mark_on_the_forehead_serves_a_public_profession:
  fixes sign :: "'e"
    and placedOpenly recallsCross supportsPublicConfession :: "'e \<Rightarrow> bool"
  assumes "placedOpenly sign"
      "recallsCross sign"
      "(\<forall> x. placedOpenly x \<longrightarrow> recallsCross x \<longrightarrow> supportsPublicConfession x)"
  shows "supportsPublicConfession sign"
  using assms by blast

lemma training_for_an_unfamiliar_public_office_gives_a_reason_for_a_sponsor:
  fixes confirmand :: "'e"
    and entersNewContest needsTraining receivesSupport :: "'e \<Rightarrow> bool"
  assumes "entersNewContest confirmand"
      "(\<forall> x. entersNewContest x \<longrightarrow> needsTraining x)"
      "(\<forall> x. needsTraining x \<longrightarrow> receivesSupport x)"
  shows "receivesSupport confirmand"
  using assms by blast

lemma completion_of_an_initiatory_work_is_assigned_to_the_higher_office:
  fixes confirmation :: "'e"
    and completesInitiation belongsToHigherMinister :: "'e \<Rightarrow> bool"
  assumes "completesInitiation confirmation"
      "(\<forall> x. completesInitiation x \<longrightarrow> belongsToHigherMinister x)"
  shows "belongsToHigherMinister confirmation"
  using assms by blast

lemma the_rites_appropriateness_is_inferred_from_the_guidance_claim_for_the_church:
  fixes rite :: "'e"
    and churchObservance guidedInWorship fitting :: "'e \<Rightarrow> bool"
  assumes "churchObservance rite"
      "(\<forall> x. churchObservance x \<longrightarrow> guidedInWorship x)"
      "(\<forall> x. guidedInWorship x \<longrightarrow> fitting x)"
  shows "fitting rite"
  using assms by blast

lemma spiritual_generation_and_growth_leave_a_distinct_office_of_nourishment:
  fixes person :: "'e"
    and livesSpiritually needsNourishment eucharisticOffice :: "'e \<Rightarrow> bool"
  assumes "livesSpiritually person"
      "(\<forall> x. livesSpiritually x \<longrightarrow> needsNourishment x)"
      "(\<forall> x. needsNourishment x \<longrightarrow> eucharisticOffice x)"
  shows "eucharisticOffice person"
  using assms by blast

lemma food_and_drink_can_form_one_complete_meal_under_a_common_end:
  fixes food drink :: "'e"
    and nourishment :: "'f"
    and endOf :: "'e \<Rightarrow> 'f"
  assumes "endOf food = nourishment"
      "endOf drink = nourishment"
      "food \<noteq> drink"
  shows "food \<noteq> drink \<and> endOf food = endOf drink"
  using assms by metis

lemma the_reality_signified_can_be_sought_when_actual_reception_is_unavailable:
  fixes person :: "'e"
    and desiresUnion actualCommunion obtainsReality :: "'e \<Rightarrow> bool"
  assumes "desiresUnion person"
      "\<not> actualCommunion person"
      "(\<forall> x. desiresUnion x \<longrightarrow> obtainsReality x)"
  shows "obtainsReality person \<and> \<not> actualCommunion person"
  using assms by blast

lemma different_names_of_one_sacrament_track_different_temporal_relations:
  fixes rite :: "'e"
    and recallsPassion expressesUnity anticipatesGlory :: "'e \<Rightarrow> bool"
  assumes "recallsPassion rite"
      "expressesUnity rite"
      "anticipatesGlory rite"
  shows "(\<exists> x. recallsPassion x \<and> expressesUnity x \<and> anticipatesGlory x)"
  using assms by blast

lemma a_final_gift_before_departure_can_strengthen_the_memory_of_its_content:
  fixes gift :: "'e"
    and givenAtDeparture recallsPassion fixesMemory :: "'e \<Rightarrow> bool"
  assumes "givenAtDeparture gift"
      "recallsPassion gift"
      "(\<forall> x. givenAtDeparture x \<longrightarrow> recallsPassion x \<longrightarrow> fixesMemory x)"
  shows "fixesMemory gift"
  using assms by blast

lemma the_pasch_can_figure_material_passional_and_nourishing_aspects_together:
  fixes lamb :: "'e"
    and figuresFood figuresPassion figuresDeliverance :: "'e \<Rightarrow> bool"
  assumes "figuresFood lamb"
      "figuresPassion lamb"
      "figuresDeliverance lamb"
  shows "(\<exists> x. figuresFood x \<and> figuresPassion x \<and> figuresDeliverance x)"
  using assms by blast

lemma grains_and_grapes_offer_parallel_figures_of_many_formed_into_one:
  fixes grains grapes :: "'e"
    and bread wine :: "'f"
    and formedFrom :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "formedFrom bread grains"
      "formedFrom wine grapes"
  shows "((\<exists> x. formedFrom x grains)) \<and> ((\<exists> y. formedFrom y grapes))"
  using assms by blast

lemma a_material_quantity_proportioned_to_an_unspecified_number_of_recipients_has_no_fixed_universal_bound_from_that_number:
  fixes first second :: "'e"
    and suitableAmount :: "'e \<Rightarrow> nat"
  assumes "suitableAmount first \<noteq> suitableAmount second"
  shows "\<not> ((\<exists> n. (\<forall> assembly. suitableAmount assembly = n)))"
  using assms by metis

lemma a_loaf_of_another_grain_fails_the_specified_species_of_matter:
  fixes loaf :: "'e"
    and wheatBread properMatter :: "'e \<Rightarrow> bool"
  assumes "\<not> wheatBread loaf"
      "(\<forall> x. properMatter x \<longrightarrow> wheatBread x)"
  shows "\<not> properMatter loaf"
  using assms by blast

lemma leavening_custom_and_the_kind_of_bread_are_distinct_conditions:
  fixes leavened unleavened :: "'e"
    and wheatBread possibleMatter :: "'e \<Rightarrow> bool"
  assumes "wheatBread leavened"
      "wheatBread unleavened"
      "(\<forall> x. wheatBread x \<longrightarrow> possibleMatter x)"
  shows "possibleMatter leavened \<and> possibleMatter unleavened"
  using assms by blast

lemma the_source_restricts_wine_in_the_proper_sense_to_the_product_of_the_vine:
  fixes drink :: "'e"
    and fruitOfVine eucharisticWine :: "'e \<Rightarrow> bool"
  assumes "\<not> fruitOfVine drink"
      "(\<forall> x. eucharisticWine x \<longrightarrow> fruitOfVine x)"
  shows "\<not> eucharisticWine drink"
  using assms by blast

lemma mixed_water_can_signify_communion_with_the_people_and_the_passion:
  fixes mixture :: "'e"
    and signifiesPeople signifiesPassion :: "'e \<Rightarrow> bool"
  assumes "signifiesPeople mixture"
      "signifiesPassion mixture"
  shows "(\<exists> x. signifiesPeople x \<and> signifiesPassion x)"
  using assms by blast

lemma a_sign_of_participation_in_the_sacrament_need_not_be_constitutive_of_its_substance:
  fixes water :: "'e"
    and signifiesParticipants belongsToConstitution :: "'e \<Rightarrow> bool"
  assumes "signifiesParticipants water"
      "\<not> belongsToConstitution water"
  shows "\<not> ((\<forall> x. signifiesParticipants x \<longrightarrow> belongsToConstitution x))"
  using assms by blast

lemma a_mixture_that_no_longer_has_the_species_of_wine_cannot_be_its_proper_matter:
  fixes mixture :: "'e"
    and remainsWine suitableMatter :: "'e \<Rightarrow> bool"
  assumes "\<not> remainsWine mixture"
      "(\<forall> m. suitableMatter m \<longrightarrow> remainsWine m)"
  shows "\<not> suitableMatter mixture"
  using assms by blast

end
