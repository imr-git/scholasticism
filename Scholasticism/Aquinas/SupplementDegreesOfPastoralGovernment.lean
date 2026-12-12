import Scholasticism.Aquinas.SupplementTonsureAndTemporalGoods

namespace Aquinas.Supplement

/-- ST Suppl. 40.4. Aaron as priest and high priest (objection 1). -/
theorem aarons_supremacy_transfers_to_every_priest_only_if_descent_from_aaron_transmits_his_high_priestly_function
    (E : Type)
    (aaron ordinary : E)
    (highestOffice : E → Prop)
    (inheritsPriestlyRole : E → E → Prop)
    (aaronic : highestOffice aaron)
    (priestlyContinuity : inheritsPriestlyRole ordinary aaron)
    (completeTransfer : ∀ x y, inheritsPriestlyRole x y → highestOffice y → highestOffice x)
    : highestOffice ordinary := completeTransfer ordinary aaron priestlyContinuity aaronic

/-- ST Suppl. 40.4. The highest sacred act (objection 2). -/
theorem the_maximal_principal_act_rules_out_a_higher_priestly_power_only_if_all_power_is_ranked_by_that_single_act
    (E F : Type)
    (priest : E)
    (eucharist : F)
    (highestActOf : F → E → Prop)
    (hasNoSuperior : E → Prop)
    (consecration : highestActOf eucharist priest)
    (oneDimension : ∀ x a, highestActOf a x → hasNoSuperior x)
    : hasNoSuperior priest := oneDimension priest eucharist consecration

/-- ST Suppl. 40.4. The priest as a figure of Christ (objection 3). -/
theorem representing_christ_in_offering_would_erase_ministerial_ranks_only_if_the_representatives_shared_the_exemplars_entire_preeminence
    (E : Type)
    (priest christ : E)
    (representsInOffering : E → E → Prop)
    (hasNoSuperior : E → Prop)
    (representation : representsInOffering priest christ)
    (head : hasNoSuperior christ)
    (transfer : ∀ x y, representsInOffering x y → hasNoSuperior y → hasNoSuperior x)
    : hasNoSuperior priest := transfer priest christ representation head

/-- ST Suppl. 40.4. The further function of perfecting (contrary argument 1). -/
theorem a_further_hierarchical_function_establishes_strict_inclusion_when_every_priestly_function_is_already_episcopal
    (E : Type)
    (perfecting : E)
    (priestly episcopal : E → Prop)
    (containment : ∀ a, priestly a → episcopal a)
    (addition : episcopal perfecting ∧ ¬ priestly perfecting)
    : (∀ a, priestly a → episcopal a) ∧ ¬ (∀ a, episcopal a → priestly a) := ⟨containment, fun h => addition.2 (h perfecting addition.1)⟩

/-- ST Suppl. 40.4. A chief among the priests (contrary argument 2). -/
theorem the_principle_of_a_chief_for_each_office_applies_to_the_priestly_college
    (E F : Type)
    (priestlyOffice : E)
    (governs : F → E → Prop)
    (corporateOffice : E → Prop)
    (institution : corporateOffice priestlyOffice)
    (politicalAnalogy : ∀ x, corporateOffice x → ∃ leader, governs leader x)
    : ∃ leader, governs leader priestlyOffice := politicalAnalogy priestlyOffice institution

/-- ST Suppl. 40.4. Two functions of Aaron (reply 1). -/
theorem a_shared_power_of_sacrifice_leaves_room_for_a_high_priestly_act_reserved_to_aaron
    (E : Type)
    (aaron otherPriest : E)
    (sacrifices entersHolyOfHolies : E → Prop)
    (shared : sacrifices aaron ∧ sacrifices otherPriest)
    (restriction : entersHolyOfHolies aaron ∧ ¬ entersHolyOfHolies otherPriest)
    : ¬ (∀ x y, sacrifices x → sacrifices y → (entersHolyOfHolies x ↔ entersHolyOfHolies y)) := fun h => restriction.2 ((h aaron otherPriest shared.1 shared.2).mp restriction.1)

/-- ST Suppl. 40.4. The scope of the concession (reply 2). -/
theorem equality_regarding_consecration_and_authority_regarding_another_act_can_hold_together
    (E : Type)
    (eucharisticAct pastoralAct : E)
    (episcopalSuperiorRegarding : E → Prop)
    (first : ¬ episcopalSuperiorRegarding eucharisticAct)
    (second : episcopalSuperiorRegarding pastoralAct)
    : ¬ (∀ a, episcopalSuperiorRegarding a) ∧ ∃ a, episcopalSuperiorRegarding a := ⟨fun h => first (h eucharisticAct), ⟨pastoralAct, second⟩⟩

/-- ST Suppl. 40.4. Different acts of one exemplar (reply 3). -/
theorem representation_of_christ_by_one_ministerial_act_does_not_exhaust_his_exemplary_functions
    (E F : Type)
    (priest bishop : E)
    (offers appoints : F)
    (representsIn : E → F → Prop)
    (priestly : representsIn priest offers)
    (episcopal : representsIn bishop appoints)
    (limit : ¬ representsIn priest appoints)
    : (∃ x, representsIn x offers) ∧ (∃ x, representsIn x appoints) ∧ ¬ (∀ x, representsIn x offers → representsIn x appoints) := ⟨⟨priest, priestly⟩, ⟨bishop, episcopal⟩, fun h => limit (h priest priestly)⟩

/-- ST Suppl. 40.5. Which sense of order the authorities use (objection 1). -/
theorem an_episcopal_rank_in_the_hierarchical_inventory_establishes_sacramental_order_only_if_the_two_senses_are_identical
    (E : Type)
    (episcopacy : E)
    (hierarchicalRank sacramentalGrade : E → Prop)
    (dionysius : hierarchicalRank episcopacy)
    (singleSense : ∀ x, hierarchicalRank x → sacramentalGrade x)
    : sacramentalGrade episcopacy := singleSense episcopacy dionysius

/-- ST Suppl. 40.5. Functions beyond those of the ordinary priest (objection 2). -/
theorem an_additional_spiritual_power_implies_a_new_order_under_the_broad_office_definition
    (E : Type)
    (episcopacy : E)
    (newDispensingPower broadOrder : E → Prop)
    (distinctFunctions : newDispensingPower episcopacy)
    (definitionByFunction : ∀ x, newDispensingPower x → broadOrder x)
    : broadOrder episcopacy := definitionByFunction episcopacy distinctFunctions

/-- ST Suppl. 40.5. A disjunction of kinds of spiritual power (objection 3). -/
theorem eliminating_pure_jurisdiction_establishes_a_power_of_order_under_an_exhaustive_division
    (E : Type)
    (episcopalPower : E)
    (spiritual pureJurisdiction broadOrderPower : E → Prop)
    (power : spiritual episcopalPower)
    (division : ∀ x, spiritual x → pureJurisdiction x ∨ broadOrderPower x)
    (excludes : ¬ pureJurisdiction episcopalPower)
    : broadOrderPower episcopalPower := (division episcopalPower power).resolve_left excludes

/-- ST Suppl. 40.5. A dependency on prior priesthood (contrary argument 1). -/
theorem a_power_necessarily_presupposing_priesthood_fails_the_independence_test_for_a_new_sacramental_grade
    (E : Type)
    (episcopacy : E)
    (requiresPriorPriesthood independentNewGrade : E → Prop)
    (prerequisite : requiresPriorPriesthood episcopacy)
    (independence : ∀ x, independentNewGrade x → ¬ requiresPriorPriesthood x)
    : ¬ independentNewGrade episcopacy := fun h => independence episcopacy h prerequisite

/-- ST Suppl. 40.5. Two days in the observed practice (contrary argument 2). -/
theorem a_sunday_conferral_is_outside_the_reported_saturday_rule_for_major_orders
    (E : Type)
    (event : E)
    (onSaturday onSunday confersMajorOrder : E → Prop)
    (day : onSunday event)
    (distinctDays : ∀ x, onSunday x → ¬ onSaturday x)
    (historicalSchedule : ∀ x, confersMajorOrder x → onSaturday x)
    : ¬ confersMajorOrder event := fun h => distinctDays event day (historicalSchedule event h)

/-- ST Suppl. 40.5. The ground of the narrower criterion (reply 2). -/
theorem a_power_over_other_sacramental_acts_remains_distinguishable_from_the_character_criterion_tied_to_the_eucharist
    (E : Type)
    (episcopacy : E)
    (addedPastoralPower addedEucharisticPower addsCharacter : E → Prop)
    (functions : addedPastoralPower episcopacy ∧ ¬ addedEucharisticPower episcopacy)
    (historicalCriterion : ∀ x, addsCharacter x → addedEucharisticPower x)
    : addedPastoralPower episcopacy ∧ ¬ addsCharacter episcopacy := ⟨functions.1, fun h => functions.2 (historicalCriterion episcopacy h)⟩

/-- ST Suppl. 40.5. Power of order in the broad sense (reply 3). -/
theorem a_broad_power_of_order_can_accompany_jurisdiction_without_creating_a_new_eucharistic_grade
    (E : Type)
    (episcopacy : E)
    (carriesJurisdiction broadOrdinalPower newEucharisticGrade : E → Prop)
    (office : carriesJurisdiction episcopacy ∧ broadOrdinalPower episcopacy)
    (sacramentalLimit : ¬ newEucharisticGrade episcopacy)
    : (∃ x, carriesJurisdiction x ∧ broadOrdinalPower x) ∧ ¬ (∀ x, broadOrdinalPower x → newEucharisticGrade x) := ⟨⟨episcopacy, office⟩, fun h => sacramentalLimit (h episcopacy office.2)⟩

/-- ST Suppl. 40.6. The promise to Peter and the grant to all (objection 1). -/
theorem a_shared_power_of_binding_and_loosing_implies_equal_jurisdiction_only_if_sharing_that_power_fixes_all_jurisdiction
    (E : Type)
    (first second : E)
    (bindsAndLooses : E → Prop)
    (jurisdiction : E → Nat)
    (commonPower : bindsAndLooses first ∧ bindsAndLooses second)
    (allEqual : ∀ x y, bindsAndLooses x → bindsAndLooses y → jurisdiction x = jurisdiction y)
    : jurisdiction first = jurisdiction second := allEqual first second commonPower.1 commonPower.2

/-- ST Suppl. 40.6. Comparing precedents for organization (objection 2). -/
theorem the_jewish_pattern_excludes_intermediate_episcopal_grades_only_if_same_structure_is_required_despite_geographical_scope
    (E : Type)
    (oldCommunity church : E)
    (intermediateGradations : E → Prop)
    (reportedPractice : ¬ intermediateGradations oldCommunity)
    (uniformity : intermediateGradations church → intermediateGradations oldCommunity)
    : ¬ intermediateGradations church := fun h => reportedPractice (uniformity h)

/-- ST Suppl. 40.6. The bishop of Ostia and the Roman bishop (objection 3). -/
theorem conferral_by_a_fellow_bishop_implies_equal_jurisdiction_only_if_consecrating_power_and_governing_scope_have_the_same_order
    (E : Type)
    (ostia pope : E)
    (consecrates : E → E → Prop)
    (rank : E → Nat)
    (exampleFromPractice : consecrates ostia pope)
    (allegedRankRule : ∀ x y, consecrates x y → rank y ≤ rank x)
    : rank pope ≤ rank ostia := allegedRankRule ostia pope exampleFromPractice

/-- ST Suppl. 40.6. The conciliar attribution in the contrary (contrary argument 1). -/
theorem the_precedence_in_the_authority_ascribed_to_constantinople_provides_a_pair_of_unequal_ranks
    (E : Type)
    (rome constantinople : E)
    (rank : E → Nat)
    (citedPrecedence : rank constantinople < rank rome)
    : ¬ (∀ x y, rank x = rank y) := fun h => (Nat.ne_of_lt citedPrecedence) (h constantinople rome)

/-- ST Suppl. 40.6. The attribution to Cyril of Alexandria (contrary argument 2). -/
theorem accepting_the_authority_attributed_to_cyril_yields_episcopal_subordination_under_the_source_reading
    (E : Type)
    (bishop apostolicSee : E)
    (obligedToObey subjectByDivineRight : E → E → Prop)
    (citedText : obligedToObey bishop apostolicSee)
    (readingOfObligation : ∀ x y, obligedToObey x y → subjectByDivineRight x y)
    : subjectByDivineRight bishop apostolicSee := readingOfObligation bishop apostolicSee citedText

/-- ST Suppl. 40.6. Priority and participation (reply 1). -/
theorem an_earlier_individual_commission_and_a_later_common_power_can_coexist
    (E : Type)
    (peter other : E)
    (earliestCommission sharedPower : E → Prop)
    (priority : earliestCommission peter ∧ ¬ earliestCommission other)
    (common : sharedPower peter ∧ sharedPower other)
    : (∃ x, sharedPower x ∧ earliestCommission x) ∧ (∃ x, sharedPower x ∧ ¬ earliestCommission x) := ⟨⟨peter, common.1, priority.1⟩, ⟨other, common.2, priority.2⟩⟩

/-- ST Suppl. 40.6. Scope across nations (reply 2). -/
theorem the_need_for_intermediate_governance_can_differ_between_one_people_and_a_community_spanning_several_provinces
    (E : Type)
    (former laterCommunity : E)
    (spansManyProvinces needsIntermediate : E → Prop)
    (extent : ¬ spansManyProvinces former ∧ spansManyProvinces laterCommunity)
    (adaptation : ∀ x, spansManyProvinces x → needsIntermediate x)
    : ¬ spansManyProvinces former ∧ needsIntermediate laterCommunity := ⟨extent.1, adaptation laterCommunity extent.2⟩

/-- ST Suppl. 40.6. The same kind of power with a wider scope (reply 3). -/
theorem equality_of_sacramental_acts_is_compatible_with_unequal_territorial_or_governing_scope
    (E F : Type)
    (bishop pope : E)
    (canPerform : E → F → Prop)
    (scope : E → Nat)
    (sharedActs : ∀ a, canPerform bishop a ↔ canPerform pope a)
    (jurisdiction : scope bishop < scope pope)
    : (∀ a, canPerform bishop a ↔ canPerform pope a) ∧ scope bishop ≠ scope pope := ⟨sharedActs, Nat.ne_of_lt jurisdiction⟩

end Aquinas.Supplement
