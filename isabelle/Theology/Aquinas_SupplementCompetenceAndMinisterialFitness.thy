theory Aquinas_SupplementCompetenceAndMinisterialFitness
  imports Aquinas_SupplementPrerequisitesForOrdination
begin

lemma a_bad_minister_can_dispense_a_valid_sacrament_without_showing_that_the_exercise_is_worthy:
  fixes minister :: "'e"
    and validlyDispenses goodLife :: "'e \<Rightarrow> bool"
  assumes "validlyDispenses minister \<and> \<not> goodLife minister"
  shows "\<not> ((\<forall> x. validlyDispenses x \<longrightarrow> goodLife x))"
  using assms by blast

lemma the_permission_for_bodily_service_transfers_only_if_it_and_sacramental_ministry_have_the_same_qualification:
  fixes person :: "'e"
    and mayServeBodily mayServeSacramentally :: "'e \<Rightarrow> bool"
  assumes "mayServeBodily person"
      "(\<forall> x. mayServeBodily x \<longrightarrow> mayServeSacramentally x)"
  shows "mayServeSacramentally person"
  using assms by blast

lemma the_universal_availability_of_remedies_requires_orders_to_be_a_remedy_appropriate_to_this_case:
  fixes person :: "'e"
    and orders :: "'f"
    and mayHelp shouldOffer :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "mayHelp orders person"
      "(\<forall> r x. mayHelp r x \<longrightarrow> shouldOffer r x)"
  shows "shouldOffer orders person"
  using assms by blast

lemma the_gloss_transfers_the_levitical_restriction_to_moral_vice_in_its_spiritual_reading:
  fixes candidate :: "'e"
    and vice symbolicBlemish mayServe :: "'e \<Rightarrow> bool"
  assumes "vice candidate"
      "(\<forall> x. vice x \<longrightarrow> symbolicBlemish x)"
      "(\<forall> x. symbolicBlemish x \<longrightarrow> \<not> mayServe x)"
  shows "\<not> mayServe candidate"
  using assms by blast

lemma jeromes_precept_for_examples_in_word_and_life_reaches_the_lower_grades_as_well_as_the_higher:
  fixes candidate :: "'e"
    and lowerMinister servesOracles mustLeadByLife :: "'e \<Rightarrow> bool"
  assumes "lowerMinister candidate"
      "(\<forall> x. lowerMinister x \<longrightarrow> servesOracles x)"
      "(\<forall> x. servesOracles x \<longrightarrow> mustLeadByLife x)"
  shows "mustLeadByLife candidate"
  using assms by blast

lemma valid_reception_and_valid_dispensation_can_coexist_with_unworthiness_in_both_actions:
  fixes cleric :: "'e"
    and effectivelyReceives effectivelyDispenses worthyReception worthyDispensation :: "'e \<Rightarrow> bool"
  assumes "effectivelyReceives cleric \<and> effectivelyDispenses cleric"
      "\<not> worthyReception cleric \<and> \<not> worthyDispensation cleric"
  shows "(effectivelyReceives cleric \<and> \<not> worthyReception cleric) \<and> (effectivelyDispenses cleric \<and> \<not> worthyDispensation cleric)"
  using assms by blast

lemma permission_for_a_bodily_service_does_not_bestow_the_mediating_office_with_its_public_and_inward_requirements:
  fixes candidate :: "'e"
    and mayServeBodily goodConscience goodReputation fittingMinister :: "'e \<Rightarrow> bool"
  assumes "mayServeBodily candidate"
      "\<not> goodConscience candidate"
      "(\<forall> x. fittingMinister x \<longrightarrow> goodConscience x \<and> goodReputation x)"
  shows "mayServeBodily candidate \<and> \<not> fittingMinister candidate"
  using assms by blast

lemma permission_for_reparative_sacraments_does_not_supply_the_prior_strength_required_for_a_perfective_sacrament:
  fixes person :: "'e"
    and canReceiveRemedy strengthened fittedForOrders :: "'e \<Rightarrow> bool"
  assumes "canReceiveRemedy person"
      "\<not> strengthened person"
      "(\<forall> x. fittedForOrders x \<longrightarrow> strengthened x)"
  shows "canReceiveRemedy person \<and> \<not> fittedForOrders person"
  using assms by blast

lemma malachis_reference_to_the_priests_law_yields_total_knowledge_only_if_the_duty_has_unrestricted_scope:
  fixes priest :: "'e"
    and charge knows :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "(\<forall> t. charge priest t)"
      "(\<forall> x t. charge x t \<longrightarrow> knows x t)"
  shows "(\<forall> t. knows priest t)"
  using assms by blast

lemma readiness_to_answer_entails_comprehensive_scholarship_only_if_no_lesser_account_can_satisfy_the_charge:
  fixes candidate :: "'e"
    and mustAnswer needsComprehensiveStudy :: "'e \<Rightarrow> bool"
  assumes "mustAnswer candidate"
      "(\<forall> x. mustAnswer x \<longrightarrow> needsComprehensiveStudy x)"
  shows "needsComprehensiveStudy candidate"
  using assms by blast

lemma reading_the_old_testament_requires_comprehensive_interpretation_only_if_every_public_reader_is_an_expositor:
  fixes reader :: "'e"
    and scripture :: "'f"
    and proclaims expounds :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "proclaims reader scripture"
      "(\<forall> x t. proclaims x t \<longrightarrow> expounds x t)"
  shows "expounds reader scripture"
  using assms by blast

lemma ordination_of_a_person_lacking_comprehensive_study_counters_a_universal_claim_about_actual_ordinations:
  fixes priest :: "'e"
    and ordained comprehensivelyEducated :: "'e \<Rightarrow> bool"
  assumes "ordained priest \<and> \<not> comprehensivelyEducated priest"
  shows "\<not> ((\<forall> x. ordained x \<longrightarrow> comprehensivelyEducated x))"
  using assms by blast

lemma the_report_of_a_holy_ordained_monk_supplies_a_counterexample_to_universal_erudition_even_among_the_holy:
  fixes monk :: "'e"
    and holy ordained learnedInAll :: "'e \<Rightarrow> bool"
  assumes "holy monk \<and> ordained monk \<and> \<not> learnedInAll monk"
  shows "\<not> ((\<forall> x. holy x \<longrightarrow> ordained x \<longrightarrow> learnedInAll x))"
  using assms by blast

lemma a_priest_without_pastoral_care_shows_that_the_primary_sacramental_act_does_not_entail_the_secondary_charge:
  fixes religious :: "'e"
    and offersEucharist hasCareOfSouls :: "'e \<Rightarrow> bool"
  assumes "offersEucharist religious \<and> \<not> hasCareOfSouls religious"
      "(\<forall> x. hasCareOfSouls x \<longrightarrow> offersEucharist x)"
  shows "((\<forall> x. hasCareOfSouls x \<longrightarrow> offersEucharist x)) \<and> \<not> ((\<forall> x. offersEucharist x \<longrightarrow> hasCareOfSouls x))"
  using assms by blast

lemma giving_a_credible_account_of_unseen_objects_does_not_require_a_demonstration_of_those_objects:
  fixes minister :: "'e"
    and givesCredibleReasons demonstratesObject :: "'e \<Rightarrow> bool"
  assumes "givesCredibleReasons minister"
      "\<not> demonstratesObject minister"
  shows "\<not> ((\<forall> x. givesCredibleReasons x \<longrightarrow> demonstratesObject x))"
  using assms by blast

lemma a_readers_duty_to_proclaim_does_not_make_him_responsible_for_a_higher_ministers_exposition:
  fixes reader :: "'e"
    and textRead :: "'f"
    and proclaims chargedToInterpret :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "proclaims reader textRead"
      "\<not> chargedToInterpret reader textRead"
  shows "\<not> ((\<forall> x t. proclaims x t \<longrightarrow> chargedToInterpret x t))"
  using assms by blast

lemma the_maxim_ascribed_to_chrysostom_would_confer_office_by_merit_only_if_its_word_priest_had_the_institutional_sense:
  fixes person :: "'e"
    and meritsHoliness holy priestInMaxim institutionalPriest :: "'e \<Rightarrow> bool"
  assumes "meritsHoliness person"
      "(\<forall> x. meritsHoliness x \<longrightarrow> holy x)"
      "(\<forall> x. holy x \<longrightarrow> priestInMaxim x)"
      "(\<forall> x. priestInMaxim x \<longrightarrow> institutionalPriest x)"
  shows "institutionalPriest person"
  using assms by blast

lemma natural_rank_by_participation_in_divine_goodness_transfers_to_office_only_if_ministerial_power_arises_from_personal_form:
  fixes person :: "'e"
    and nearerToGod higherEcclesialGrade :: "'e \<Rightarrow> bool"
  assumes "nearerToGod person"
      "(\<forall> x. nearerToGod x \<longrightarrow> higherEcclesialGrade x)"
  shows "higherEcclesialGrade person"
  using assms by blast

lemma loss_of_holiness_with_persistence_of_order_rules_out_their_identity_as_temporal_statuses:
  fixes later :: "'e"
    and holyAt holdsOrderAt :: "'e \<Rightarrow> bool"
  assumes "\<not> holyAt later"
      "holdsOrderAt later"
  shows "\<not> ((\<forall> t. holdsOrderAt t \<longleftrightarrow> holyAt t))"
  using assms by blast

lemma the_etymological_sense_of_giving_sacred_help_can_apply_beyond_those_in_the_office_of_dispenser:
  fixes holyLayperson :: "'e"
    and givesSacredHelp dispensesSacraments :: "'e \<Rightarrow> bool"
  assumes "givesSacredHelp holyLayperson"
      "\<not> dispensesSacraments holyLayperson"
  shows "\<not> ((\<forall> x. givesSacredHelp x \<longrightarrow> dispensesSacraments x))"
  using assms by blast

lemma instrumental_ministry_does_not_entail_that_personal_holiness_is_the_efficient_source_of_the_gift:
  fixes minister :: "'e"
    and transmitsInstrumentally causesByOwnHoliness :: "'e \<Rightarrow> bool"
  assumes "transmitsInstrumentally minister"
      "\<not> causesByOwnHoliness minister"
  shows "\<not> ((\<forall> x. transmitsInstrumentally x \<longrightarrow> causesByOwnHoliness x))"
  using assms by blast

end
