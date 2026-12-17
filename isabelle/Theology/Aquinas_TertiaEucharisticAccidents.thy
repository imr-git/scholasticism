theory Aquinas_TertiaEucharisticAccidents
  imports Aquinas_TertiaEucharisticPresence
begin

lemma preservation_by_a_first_cause_need_not_require_the_ordinary_secondary_subject:
  fixes species :: "'e"
    and speciallySustained hasBeing inheresInBread :: "'e \<Rightarrow> bool"
  assumes "speciallySustained species"
      "(\<forall> x. speciallySustained x \<longrightarrow> hasBeing x)"
      "\<not> inheresInBread species"
  shows "hasBeing species \<and> \<not> inheresInBread species"
  using assms by blast

lemma dimensive_quantity_supplies_a_created_support_for_other_remaining_qualities:
  fixes color quantity :: "'e"
    and inheresIn occupiesDeterminatePosition :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "inheresIn color quantity"
      "(\<forall> x y. inheresIn x y \<longrightarrow> occupiesDeterminatePosition x y)"
  shows "(\<exists> subject. inheresIn color subject \<and> occupiesDeterminatePosition color subject)"
  using assms by blast

lemma actual_remaining_qualities_can_act_on_an_external_recipient:
  fixes quality recipient :: "'e"
    and activeUpon :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and existsActually fittedToAct :: "'e \<Rightarrow> bool"
  assumes "existsActually quality"
      "fittedToAct quality"
      "(\<forall> x y. existsActually x \<longrightarrow> fittedToAct x \<longrightarrow> activeUpon x y)"
  shows "activeUpon quality recipient"
  using assms by blast

lemma loss_of_the_kind_identifying_appearances_ends_their_sacramental_role:
  fixes caseOfCorruption :: "'e"
    and identifiesAsBread remainsConsecratedSpecies :: "'e \<Rightarrow> bool"
  assumes "\<not> identifiesAsBread caseOfCorruption"
      "(\<forall> x. remainsConsecratedSpecies x \<longrightarrow> identifiesAsBread x)"
  shows "\<not> remainsConsecratedSpecies caseOfCorruption"
  using assms by blast

lemma a_prior_miracle_can_establish_a_capacity_for_later_generation:
  fixes quantity :: "'e"
    and sustainedAsSubstitute enablesGeneration requiresFreshMiracle :: "'e \<Rightarrow> bool"
  assumes "sustainedAsSubstitute quantity"
      "(\<forall> x. sustainedAsSubstitute x \<longrightarrow> enablesGeneration x)"
      "(\<forall> x. sustainedAsSubstitute x \<longrightarrow> \<not> requiresFreshMiracle x)"
  shows "enablesGeneration quantity \<and> \<not> requiresFreshMiracle quantity"
  using assms by blast

lemma conversion_into_the_substance_of_the_eater_supplies_the_definition_of_nourishment:
  fixes species eater :: "'e"
    and assimilatedInto nourishes :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "assimilatedInto species eater"
      "(\<forall> x y. assimilatedInto x y \<longrightarrow> nourishes x y)"
  shows "nourishes species eater"
  using assms by blast

lemma a_fraction_of_the_dimensive_species_does_not_entail_a_fracture_of_christ:
  fixes species body :: "'e"
    and fractured :: "'e \<Rightarrow> bool"
  assumes "fractured species"
      "\<not> fractured body"
  shows "species \<noteq> body"
  using assms by metis

lemma loss_of_wine_species_in_one_portion_need_not_affect_another_portion:
  fixes changed untouched :: "'e"
    and wineSpecies remainsPresence :: "'e \<Rightarrow> bool"
  assumes "\<not> wineSpecies changed"
      "wineSpecies untouched"
      "(\<forall> p. remainsPresence p \<longleftrightarrow> wineSpecies p)"
  shows "\<not> remainsPresence changed \<and> remainsPresence untouched"
  using assms by blast

lemma speaking_in_christs_person_distinguishes_the_ministers_role_from_the_efficient_source:
  fixes priest christ :: "'e"
    and speaksInPersonOf institutesForm :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and words :: "'e"
  assumes "speaksInPersonOf priest christ"
      "institutesForm christ words"
  shows "(\<exists> x. speaksInPersonOf priest x \<and> institutesForm x words)"
  using assms by blast

lemma the_form_can_designate_a_present_substantial_terminus_without_naming_bread_as_its_subject:
  fixes words :: "'e"
    and designatesBody namesBreadAsSubject :: "'e \<Rightarrow> bool"
  assumes "designatesBody words"
      "\<not> namesBreadAsSubject words"
  shows "\<not> ((\<forall> x. designatesBody x \<longrightarrow> namesBreadAsSubject x))"
  using assms by blast

lemma the_additional_words_describe_the_blood_as_poured_out_for_saving_effects:
  fixes formula :: "'e"
    and namesBlood signifiesPassion namesRemission :: "'e \<Rightarrow> bool"
  assumes "namesBlood formula"
      "signifiesPassion formula"
      "namesRemission formula"
  shows "(\<exists> x. namesBlood x \<and> signifiesPassion x \<and> namesRemission x)"
  using assms by blast

lemma words_can_have_instrumental_efficacy_when_the_power_is_received_from_christ:
  fixes ministerialWords :: "'e"
    and utteredInChristsPerson receivesPower instrumentallyEffective :: "'e \<Rightarrow> bool"
  assumes "utteredInChristsPerson ministerialWords"
      "(\<forall> x. utteredInChristsPerson x \<longrightarrow> receivesPower x)"
      "(\<forall> x. receivesPower x \<longrightarrow> instrumentallyEffective x)"
  shows "instrumentallyEffective ministerialWords"
  using assms by blast

lemma a_demonstrative_can_refer_to_the_contents_under_species_without_predicating_independent_bread:
  fixes before after :: "'e"
    and contents :: "'e \<Rightarrow> 'f"
    and bread body :: "'f"
  assumes "contents before = bread"
      "contents after = body"
      "bread \<noteq> body"
  shows "contents before \<noteq> contents after"
  using assms by metis

lemma the_effect_of_the_first_complete_form_does_not_await_completion_of_the_second:
  fixes instant :: "'e"
    and bodyFormComplete bloodFormComplete bodyPresent :: "'e \<Rightarrow> bool"
  assumes "bodyFormComplete instant"
      "\<not> bloodFormComplete instant"
      "(\<forall> t. bodyFormComplete t \<longrightarrow> bodyPresent t)"
  shows "bodyPresent instant \<and> \<not> bloodFormComplete instant"
  using assms by blast

lemma the_proper_effect_of_spiritual_nourishment_presupposes_grace:
  fixes recipient :: "'e"
    and spirituallyNourished hasCharity hasGrace :: "'e \<Rightarrow> bool"
  assumes "spirituallyNourished recipient"
      "(\<forall> x. spirituallyNourished x \<longrightarrow> hasCharity x)"
      "(\<forall> x. hasCharity x \<longrightarrow> hasGrace x)"
  shows "hasGrace recipient"
  using assms by blast

lemma an_earnest_of_glory_can_be_received_before_its_full_possession:
  fixes recipient :: "'e"
    and hasPledge presentlyImmortal orderedToGlory :: "'e \<Rightarrow> bool"
  assumes "hasPledge recipient"
      "\<not> presentlyImmortal recipient"
      "(\<forall> x. hasPledge x \<longrightarrow> orderedToGlory x)"
  shows "orderedToGlory recipient \<and> \<not> presentlyImmortal recipient"
  using assms by blast

lemma a_forgotten_fault_and_an_attachment_to_recognized_fault_are_distinct_cases:
  fixes person :: "'e"
    and unawareOfFault freelyAttached approachesDevoutly perfectedContrition :: "'e \<Rightarrow> bool"
  assumes "unawareOfFault person"
      "approachesDevoutly person"
      "(\<forall> x. unawareOfFault x \<longrightarrow> approachesDevoutly x \<longrightarrow> \<not> freelyAttached x \<and> perfectedContrition x)"
  shows "\<not> freelyAttached person \<and> perfectedContrition person"
  using assms by blast

lemma food_restoring_charity_can_remedy_a_defect_comparable_to_daily_loss:
  fixes person :: "'e"
    and refreshesCharity repairsDailyFailings :: "'e \<Rightarrow> bool"
  assumes "refreshesCharity person"
      "(\<forall> x. refreshesCharity x \<longrightarrow> repairsDailyFailings x)"
  shows "repairsDailyFailings person"
  using assms by blast

lemma an_offering_of_sufficient_worth_need_not_cancel_an_entire_debt_in_each_recipient:
  fixes intrinsicWorth debt appropriated :: "nat"
  assumes "debt \<le> intrinsicWorth"
      "appropriated < debt"
  shows "debt \<le> intrinsicWorth \<and> appropriated \<noteq> debt"
  using assms by auto

lemma spiritual_strength_can_protect_against_future_sin_without_implying_impeccability:
  fixes person :: "'e"
    and fortified receivesPreventiveHelp canStillFall :: "'e \<Rightarrow> bool"
  assumes "fortified person"
      "(\<forall> x. fortified x \<longrightarrow> receivesPreventiveHelp x)"
      "canStillFall person"
  shows "receivesPreventiveHelp person \<and> canStillFall person"
  using assms by blast

lemma the_recipient_of_a_sacrament_and_the_beneficiary_of_an_offering_can_differ:
  fixes celebrant beneficiary :: "'e"
    and receives offeredFor :: "'e \<Rightarrow> bool"
  assumes "receives celebrant"
      "offeredFor beneficiary"
      "\<not> receives beneficiary"
  shows "((\<exists> x. receives x)) \<and> ((\<exists> y. offeredFor y \<and> \<not> receives y))"
  using assms by blast

lemma distraction_can_impede_actual_fervor_without_removing_habitual_charity:
  fixes person :: "'e"
    and distracted ferventAct increasesHabitualCharity :: "'e \<Rightarrow> bool"
  assumes "distracted person"
      "(\<forall> x. distracted x \<longrightarrow> \<not> ferventAct x)"
      "increasesHabitualCharity person"
  shows "\<not> ferventAct person \<and> increasesHabitualCharity person"
  using assms by blast

end
