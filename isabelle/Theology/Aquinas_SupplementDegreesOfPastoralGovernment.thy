theory Aquinas_SupplementDegreesOfPastoralGovernment
  imports Aquinas_SupplementTonsureAndTemporalGoods
begin

lemma aarons_supremacy_transfers_to_every_priest_only_if_descent_from_aaron_transmits_his_high_priestly_function:
  fixes aaron ordinary :: "'e"
    and highestOffice :: "'e \<Rightarrow> bool"
    and inheritsPriestlyRole :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "highestOffice aaron"
      "inheritsPriestlyRole ordinary aaron"
      "(\<forall> x y. inheritsPriestlyRole x y \<longrightarrow> highestOffice y \<longrightarrow> highestOffice x)"
  shows "highestOffice ordinary"
  using assms by blast

lemma the_maximal_principal_act_rules_out_a_higher_priestly_power_only_if_all_power_is_ranked_by_that_single_act:
  fixes priest :: "'e"
    and eucharist :: "'f"
    and highestActOf :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and hasNoSuperior :: "'e \<Rightarrow> bool"
  assumes "highestActOf eucharist priest"
      "(\<forall> x a. highestActOf a x \<longrightarrow> hasNoSuperior x)"
  shows "hasNoSuperior priest"
  using assms by blast

lemma representing_christ_in_offering_would_erase_ministerial_ranks_only_if_the_representatives_shared_the_exemplars_entire_preeminence:
  fixes priest christ :: "'e"
    and representsInOffering :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and hasNoSuperior :: "'e \<Rightarrow> bool"
  assumes "representsInOffering priest christ"
      "hasNoSuperior christ"
      "(\<forall> x y. representsInOffering x y \<longrightarrow> hasNoSuperior y \<longrightarrow> hasNoSuperior x)"
  shows "hasNoSuperior priest"
  using assms by blast

lemma a_further_hierarchical_function_establishes_strict_inclusion_when_every_priestly_function_is_already_episcopal:
  fixes perfecting :: "'e"
    and priestly episcopal :: "'e \<Rightarrow> bool"
  assumes "(\<forall> a. priestly a \<longrightarrow> episcopal a)"
      "episcopal perfecting \<and> \<not> priestly perfecting"
  shows "((\<forall> a. priestly a \<longrightarrow> episcopal a)) \<and> \<not> ((\<forall> a. episcopal a \<longrightarrow> priestly a))"
  using assms by blast

lemma the_principle_of_a_chief_for_each_office_applies_to_the_priestly_college:
  fixes priestlyOffice :: "'e"
    and governs :: "'f \<Rightarrow> 'e \<Rightarrow> bool"
    and corporateOffice :: "'e \<Rightarrow> bool"
  assumes "corporateOffice priestlyOffice"
      "(\<forall> x. corporateOffice x \<longrightarrow> (\<exists> leader. governs leader x))"
  shows "(\<exists> leader. governs leader priestlyOffice)"
  using assms by blast

lemma a_shared_power_of_sacrifice_leaves_room_for_a_high_priestly_act_reserved_to_aaron:
  fixes aaron otherPriest :: "'e"
    and sacrifices entersHolyOfHolies :: "'e \<Rightarrow> bool"
  assumes "sacrifices aaron \<and> sacrifices otherPriest"
      "entersHolyOfHolies aaron \<and> \<not> entersHolyOfHolies otherPriest"
  shows "\<not> ((\<forall> x y. sacrifices x \<longrightarrow> sacrifices y \<longrightarrow> (entersHolyOfHolies x \<longleftrightarrow> entersHolyOfHolies y)))"
  using assms by blast

lemma equality_regarding_consecration_and_authority_regarding_another_act_can_hold_together:
  fixes eucharisticAct pastoralAct :: "'e"
    and episcopalSuperiorRegarding :: "'e \<Rightarrow> bool"
  assumes "\<not> episcopalSuperiorRegarding eucharisticAct"
      "episcopalSuperiorRegarding pastoralAct"
  shows "\<not> ((\<forall> a. episcopalSuperiorRegarding a)) \<and> (\<exists> a. episcopalSuperiorRegarding a)"
  using assms by blast

lemma representation_of_christ_by_one_ministerial_act_does_not_exhaust_his_exemplary_functions:
  fixes priest bishop :: "'e"
    and offers appoints :: "'f"
    and representsIn :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
  assumes "representsIn priest offers"
      "representsIn bishop appoints"
      "\<not> representsIn priest appoints"
  shows "((\<exists> x. representsIn x offers)) \<and> ((\<exists> x. representsIn x appoints)) \<and> \<not> ((\<forall> x. representsIn x offers \<longrightarrow> representsIn x appoints))"
  using assms by blast

lemma an_episcopal_rank_in_the_hierarchical_inventory_establishes_sacramental_order_only_if_the_two_senses_are_identical:
  fixes episcopacy :: "'e"
    and hierarchicalRank sacramentalGrade :: "'e \<Rightarrow> bool"
  assumes "hierarchicalRank episcopacy"
      "(\<forall> x. hierarchicalRank x \<longrightarrow> sacramentalGrade x)"
  shows "sacramentalGrade episcopacy"
  using assms by blast

lemma an_additional_spiritual_power_implies_a_new_order_under_the_broad_office_definition:
  fixes episcopacy :: "'e"
    and newDispensingPower broadOrder :: "'e \<Rightarrow> bool"
  assumes "newDispensingPower episcopacy"
      "(\<forall> x. newDispensingPower x \<longrightarrow> broadOrder x)"
  shows "broadOrder episcopacy"
  using assms by blast

lemma eliminating_pure_jurisdiction_establishes_a_power_of_order_under_an_exhaustive_division:
  fixes episcopalPower :: "'e"
    and spiritual pureJurisdiction broadOrderPower :: "'e \<Rightarrow> bool"
  assumes "spiritual episcopalPower"
      "(\<forall> x. spiritual x \<longrightarrow> pureJurisdiction x \<or> broadOrderPower x)"
      "\<not> pureJurisdiction episcopalPower"
  shows "broadOrderPower episcopalPower"
  using assms by blast

lemma a_power_necessarily_presupposing_priesthood_fails_the_independence_test_for_a_new_sacramental_grade:
  fixes episcopacy :: "'e"
    and requiresPriorPriesthood independentNewGrade :: "'e \<Rightarrow> bool"
  assumes "requiresPriorPriesthood episcopacy"
      "(\<forall> x. independentNewGrade x \<longrightarrow> \<not> requiresPriorPriesthood x)"
  shows "\<not> independentNewGrade episcopacy"
  using assms by blast

lemma a_sunday_conferral_is_outside_the_reported_saturday_rule_for_major_orders:
  fixes event :: "'e"
    and onSaturday onSunday confersMajorOrder :: "'e \<Rightarrow> bool"
  assumes "onSunday event"
      "(\<forall> x. onSunday x \<longrightarrow> \<not> onSaturday x)"
      "(\<forall> x. confersMajorOrder x \<longrightarrow> onSaturday x)"
  shows "\<not> confersMajorOrder event"
  using assms by blast

lemma a_power_over_other_sacramental_acts_remains_distinguishable_from_the_character_criterion_tied_to_the_eucharist:
  fixes episcopacy :: "'e"
    and addedPastoralPower addedEucharisticPower addsCharacter :: "'e \<Rightarrow> bool"
  assumes "addedPastoralPower episcopacy \<and> \<not> addedEucharisticPower episcopacy"
      "(\<forall> x. addsCharacter x \<longrightarrow> addedEucharisticPower x)"
  shows "addedPastoralPower episcopacy \<and> \<not> addsCharacter episcopacy"
  using assms by blast

lemma a_broad_power_of_order_can_accompany_jurisdiction_without_creating_a_new_eucharistic_grade:
  fixes episcopacy :: "'e"
    and carriesJurisdiction broadOrdinalPower newEucharisticGrade :: "'e \<Rightarrow> bool"
  assumes "carriesJurisdiction episcopacy \<and> broadOrdinalPower episcopacy"
      "\<not> newEucharisticGrade episcopacy"
  shows "((\<exists> x. carriesJurisdiction x \<and> broadOrdinalPower x)) \<and> \<not> ((\<forall> x. broadOrdinalPower x \<longrightarrow> newEucharisticGrade x))"
  using assms by blast

lemma a_shared_power_of_binding_and_loosing_implies_equal_jurisdiction_only_if_sharing_that_power_fixes_all_jurisdiction:
  fixes first second :: "'e"
    and bindsAndLooses :: "'e \<Rightarrow> bool"
    and jurisdiction :: "'e \<Rightarrow> nat"
  assumes "bindsAndLooses first \<and> bindsAndLooses second"
      "(\<forall> x y. bindsAndLooses x \<longrightarrow> bindsAndLooses y \<longrightarrow> jurisdiction x = jurisdiction y)"
  shows "jurisdiction first = jurisdiction second"
  using assms by blast

lemma the_jewish_pattern_excludes_intermediate_episcopal_grades_only_if_same_structure_is_required_despite_geographical_scope:
  fixes oldCommunity church :: "'e"
    and intermediateGradations :: "'e \<Rightarrow> bool"
  assumes "\<not> intermediateGradations oldCommunity"
      "intermediateGradations church \<longrightarrow> intermediateGradations oldCommunity"
  shows "\<not> intermediateGradations church"
  using assms by blast

lemma conferral_by_a_fellow_bishop_implies_equal_jurisdiction_only_if_consecrating_power_and_governing_scope_have_the_same_order:
  fixes ostia pope :: "'e"
    and consecrates :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
    and rank :: "'e \<Rightarrow> nat"
  assumes "consecrates ostia pope"
      "(\<forall> x y. consecrates x y \<longrightarrow> rank y \<le> rank x)"
  shows "rank pope \<le> rank ostia"
  using assms by blast

lemma the_precedence_in_the_authority_ascribed_to_constantinople_provides_a_pair_of_unequal_ranks:
  fixes rome constantinople :: "'e"
    and rank :: "'e \<Rightarrow> nat"
  assumes "rank constantinople < rank rome"
  shows "\<not> ((\<forall> x y. rank x = rank y))"
  using assms by (metis less_irrefl)

lemma accepting_the_authority_attributed_to_cyril_yields_episcopal_subordination_under_the_source_reading:
  fixes bishop apostolicSee :: "'e"
    and obligedToObey subjectByDivineRight :: "'e \<Rightarrow> 'e \<Rightarrow> bool"
  assumes "obligedToObey bishop apostolicSee"
      "(\<forall> x y. obligedToObey x y \<longrightarrow> subjectByDivineRight x y)"
  shows "subjectByDivineRight bishop apostolicSee"
  using assms by blast

lemma an_earlier_individual_commission_and_a_later_common_power_can_coexist:
  fixes peter other :: "'e"
    and earliestCommission sharedPower :: "'e \<Rightarrow> bool"
  assumes "earliestCommission peter \<and> \<not> earliestCommission other"
      "sharedPower peter \<and> sharedPower other"
  shows "((\<exists> x. sharedPower x \<and> earliestCommission x)) \<and> ((\<exists> x. sharedPower x \<and> \<not> earliestCommission x))"
  using assms by blast

lemma the_need_for_intermediate_governance_can_differ_between_one_people_and_a_community_spanning_several_provinces:
  fixes former laterCommunity :: "'e"
    and spansManyProvinces needsIntermediate :: "'e \<Rightarrow> bool"
  assumes "\<not> spansManyProvinces former \<and> spansManyProvinces laterCommunity"
      "(\<forall> x. spansManyProvinces x \<longrightarrow> needsIntermediate x)"
  shows "\<not> spansManyProvinces former \<and> needsIntermediate laterCommunity"
  using assms by blast

lemma equality_of_sacramental_acts_is_compatible_with_unequal_territorial_or_governing_scope:
  fixes bishop pope :: "'e"
    and canPerform :: "'e \<Rightarrow> 'f \<Rightarrow> bool"
    and scope :: "'e \<Rightarrow> nat"
  assumes "(\<forall> a. canPerform bishop a \<longleftrightarrow> canPerform pope a)"
      "scope bishop < scope pope"
  shows "((\<forall> a. canPerform bishop a \<longleftrightarrow> canPerform pope a)) \<and> scope bishop \<noteq> scope pope"
  using assms by auto

end
