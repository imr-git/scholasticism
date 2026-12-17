import Scholasticism.Aquinas.SupplementOrderAndUseOfMaritalGoods

namespace Aquinas.Supplement

/-- ST Suppl. 49.5. A natural movement and a complete choice (objection 1). -/
theorem the_goodness_of_a_natural_movement_excludes_fault_in_the_whole_choice_only_if_no_further_ordering_is_needed
    (E : Type)
    (act : E)
    (naturalMovement completeMoralOrder freeFromFault : E → Prop)
    (natural : naturalMovement act)
    (sufficiency : ∀ x, naturalMovement x → completeMoralOrder x)
    (rightAction : ∀ x, completeMoralOrder x → freeFromFault x)
    : freeFromFault act := rightAction act (sufficiency act natural)

/-- ST Suppl. 49.5. The remedy in 1 Corinthians 7 (objection 2). -/
theorem avoidance_of_fornication_looks_like_an_excuse_outside_fidelity_only_if_helping_a_spouse_is_outside_rendering_what_is_due
    (E : Type)
    (act : E)
    (avoidsFornication underFidelity excused : E → Prop)
    (remedial : avoidsFornication act)
    (unclassified : ¬ underFidelity act)
    (generalExcuse : ∀ x, avoidsFornication x → excused x)
    : ∃ x, excused x ∧ ¬ underFidelity x := ⟨act, generalExcuse act remedial, unclassified⟩

/-- ST Suppl. 49.5. One feature of justice and the whole act (objection 3). -/
theorem the_absence_of_injustice_in_one_respect_excludes_all_fault_only_if_that_respect_exhausts_moral_assessment
    (E : Type)
    (act : E)
    (violatesJustice sinful : E → Prop)
    (claimedEntitlement : ¬ violatesJustice act)
    (exhaustive : ∀ x, sinful x → violatesJustice x)
    : ¬ sinful act := fun h => claimedEntitlement (exhaustive act h)

/-- ST Suppl. 49.5. Bodily health as an intention (objection 4). -/
theorem a_good_kind_and_an_intended_bodily_benefit_supply_a_good_act_only_if_the_means_are_suitable_to_that_end
    (E : Type)
    (act : E)
    (goodInKind intendsHealth rightUse : E → Prop)
    (kindOfAct : goodInKind act)
    (health : intendsHealth act)
    (unrestricted : ∀ x, goodInKind x → intendsHealth x → rightUse x)
    : rightUse act := unrestricted act kindOfAct health

/-- ST Suppl. 49.5. Removing the cause of moral order (contrary argument 1). -/
theorem removal_of_every_ground_of_rectitude_excludes_the_excuse_when_the_marital_goods_supply_all_its_relevant_causes
    (E F : Type)
    (act : E)
    (relevantGood : F → Prop)
    (intended : E → F → Prop)
    (whollyExcused : E → Prop)
    (absence : ∀ g, relevantGood g → ¬ intended act g)
    (requiredGround : ∀ x, whollyExcused x → ∃ g, relevantGood g ∧ intended x g)
    : ¬ whollyExcused act := fun h => (requiredGround act h).elim (fun g hg => absence g hg.1 hg.2)

/-- ST Suppl. 49.5. What differentiates the action morally (contrary argument 2). -/
theorem the_claim_that_a_marital_act_needs_a_distinguishing_good_depends_on_its_moral_comparison_with_fornication
    (E : Type)
    (marital other : E)
    (groundedInGoods sinful : E → Prop)
    (comparison : sinful other)
    (absent : ¬ groundedInGoods marital)
    (sameAssessment : ∀ x, ¬ groundedInGoods x → (sinful x ↔ sinful other))
    : sinful marital := ((sameAssessment marital absent).mpr comparison)

theorem only_the_two_motives_governed_by_justice_or_religion_have_the_meritorious_assessment_in_the_earlier_case_division (motive : ConjugalIntention) :
    assessConjugalIntention motive = .meritorious ↔ motive = .justice ∨ motive = .religion :=
  (the_assessment_of_a_deliberate_act_in_grace_distinguishes_two_virtuous_intentions_and_two_extents_of_desire motive).1

/-- ST Suppl. 49.5. Nature and the further intention (reply 1). -/
theorem a_natural_impulse_can_be_good_as_natural_while_needing_actual_or_habitual_order_to_a_further_end
    (E : Type)
    (act : E)
    (natural actualFurtherOrder habitualFurtherOrder complete : E → Prop)
    (inclination : natural act)
    (neither : ¬ actualFurtherOrder act ∧ ¬ habitualFurtherOrder act)
    (necessity : ∀ x, complete x → actualFurtherOrder x ∨ habitualFurtherOrder x)
    : natural act ∧ ¬ complete act := ⟨inclination, fun h => (necessity act h).elim neither.1 neither.2⟩

/-- ST Suppl. 49.5. Whose danger the person aims to avert (reply 2). -/
theorem helping_the_spouse_and_seeking_ones_own_relief_can_have_distinct_assessments_under_the_article
    (E : Type)
    (helpsSpouse relievesSelf : E)
    (rendersDue whollyExcused venial : E → Prop)
    (forOther : rendersDue helpsSpouse)
    (justice : ∀ x, rendersDue x → whollyExcused x)
    (solelyForSelf : venial relievesSelf)
    (distinctAssessments : ∀ x, venial x → ¬ whollyExcused x)
    : whollyExcused helpsSpouse ∧ ¬ whollyExcused relievesSelf := ⟨justice helpsSpouse forOther, distinctAssessments relievesSelf solelyForSelf⟩

/-- ST Suppl. 49.5. One circumstance and the whole assessment (reply 3). -/
theorem a_due_circumstance_about_the_partner_does_not_entail_that_every_circumstance_of_the_use_is_due
    (E : Type)
    (partner otherCircumstance : E)
    (due : E → Prop)
    (oneProper : due partner)
    (anotherLacking : ¬ due otherCircumstance)
    : due partner ∧ ¬ (∀ x, due x) := ⟨oneProper, fun h => anotherLacking (h otherCircumstance)⟩

/-- ST Suppl. 49.5. The baptismal comparison (reply 4). -/
theorem a_good_end_does_not_by_itself_make_the_means_a_fitting_way_to_seek_it
    (E F : Type)
    (baptism : E)
    (bodilyHealth : F)
    (goodEnd : F → Prop)
    (orderedTo properUse : E → F → Prop)
    (health : goodEnd bodilyHealth)
    (soleBodilyAim : ¬ orderedTo baptism bodilyHealth)
    (proportionality : ∀ m e, properUse m e → orderedTo m e)
    : goodEnd bodilyHealth ∧ ¬ properUse baptism bodilyHealth := ⟨health, fun h => soleBodilyAim (proportionality baptism bodilyHealth h)⟩

/-- ST Suppl. 49.6. The scope of the saying attributed to Jerome (objection 1). -/
theorem the_saying_attributed_to_jerome_establishes_universal_mortal_fault_only_on_an_unrestricted_reading_of_its_object
    (E : Type)
    (act : E)
    (aimsAtPleasure seeksAsWithProstitute condemned mortal : E → Prop)
    (motive : aimsAtPleasure act)
    (identification : ∀ x, aimsAtPleasure x → seeksAsWithProstitute x)
    (jerome : ∀ x, seeksAsWithProstitute x → condemned x)
    (strictReading : ∀ x, condemned x → mortal x)
    : mortal act := strictReading act (jerome act (identification act motive))

/-- ST Suppl. 49.6. Consent to pleasure (objection 2). -/
theorem the_generalization_about_consent_to_pleasure_requires_the_pleasure_to_be_of_an_act_that_is_itself_mortally_wrong
    (E : Type)
    (act : E)
    (consentsToPleasure pleasureOfMortalAct mortal : E → Prop)
    (consent : consentsToPleasure act)
    (classification : pleasureOfMortalAct act)
    (rule : ∀ x, consentsToPleasure x → pleasureOfMortalAct x → mortal x)
    : mortal act := rule act consent classification

/-- ST Suppl. 49.6. Use and enjoyment of a created good (objection 3). -/
theorem absence_of_actual_reference_to_god_implies_mortal_fault_only_if_it_sets_the_created_good_up_as_the_final_end
    (E : Type)
    (act : E)
    (activelyRefersToGod creatureAsFinalEnd mortal : E → Prop)
    (actualAttention : ¬ activelyRefersToGod act)
    (identification : ∀ x, ¬ activelyRefersToGod x → creatureAsFinalEnd x)
    (finality : ∀ x, creatureAsFinalEnd x → mortal x)
    : mortal act := finality act (identification act actualAttention)

/-- ST Suppl. 49.6. A historical restriction at church (objection 4). -/
theorem restriction_from_church_proves_mortal_sin_only_if_every_such_restriction_amounts_to_excommunication
    (E : Type)
    (person : E)
    (keptFromEntry excommunicated mortallyAtFault : E → Prop)
    (reportedDiscipline : keptFromEntry person)
    (assimilation : ∀ x, keptFromEntry x → excommunicated x)
    (severity : ∀ x, excommunicated x → mortallyAtFault x)
    : mortallyAtFault person := severity person (assimilation person reportedDiscipline)

/-- ST Suppl. 49.6. Daily faults and the Lord’s Prayer (contrary argument 1). -/
theorem a_desire_classed_with_daily_faults_refutes_the_claim_that_each_such_act_is_mortal
    (E : Type)
    (caseAtIssue : E)
    (seeksPleasure dailyFault mortal : E → Prop)
    (augustine : seeksPleasure caseAtIssue ∧ dailyFault caseAtIssue)
    (distinction : ∀ x, dailyFault x → ¬ mortal x)
    : ¬ (∀ x, seeksPleasure x → mortal x) := fun h => distinction caseAtIssue augustine.2 (h caseAtIssue augustine.1)

/-- ST Suppl. 49.6. Comparison with food (contrary argument 2). -/
theorem seeking_pleasure_in_eating_gives_an_analogy_against_always_assigning_mortal_fault_to_pleasure_as_a_motive
    (E : Type)
    (foodAct maritalAct : E)
    (seeksPleasure mortal : E → Prop)
    (food : seeksPleasure foodAct ∧ ¬ mortal foodAct)
    (comparable : seeksPleasure maritalAct)
    (parity : ∀ x y, seeksPleasure x → ¬ mortal x → seeksPleasure y → ¬ mortal y)
    : ¬ mortal maritalAct := parity foodAct maritalAct food.1 food.2 comparable

theorem the_bounded_and_unbounded_desire_cases_retain_different_assessments_when_both_seek_pleasure :
    assessConjugalIntention .boundedDesire = .venial ∧ assessConjugalIntention .unboundedDesire = .mortal :=
  ⟨(the_assessment_of_a_deliberate_act_in_grace_distinguishes_two_virtuous_intentions_and_two_extents_of_desire .boundedDesire).2.1.mpr rfl,
   (the_assessment_of_a_deliberate_act_in_grace_distinguishes_two_virtuous_intentions_and_two_extents_of_desire .unboundedDesire).2.2.mpr rfl⟩

/-- ST Suppl. 49.6. What is condemned in the comparison (reply 1). -/
theorem indifference_to_the_marital_relationship_is_the_feature_the_source_selects_in_the_condemned_pleasure
    (E : Type)
    (person : E)
    (ignoresSpousalRelation seeksAsWithProstitute : E → Prop)
    (attitude : ignoresSpousalRelation person)
    (interpretation : ∀ x, ignoresSpousalRelation x → seeksAsWithProstitute x)
    : seeksAsWithProstitute person := interpretation person attitude

/-- ST Suppl. 49.6. The pleasure takes its qualification from the act (reply 2). -/
theorem the_rule_about_delight_in_a_mortally_wrong_act_does_not_apply_without_that_kind_of_underlying_act
    (E : Type)
    (act : E)
    (pleasureOfMortalAct consentsToItsPleasure : E → Prop)
    (permissionOfKind : ¬ pleasureOfMortalAct act)
    (pleasure : consentsToItsPleasure act)
    : ¬ (∀ x, consentsToItsPleasure x → pleasureOfMortalAct x) := fun h => permissionOfKind (h act pleasure)

/-- ST Suppl. 49.6. Habitual reference and the final end (reply 3). -/
theorem habitual_reference_to_god_and_the_absence_of_present_attention_can_coexist_without_treating_the_created_good_as_final
    (E : Type)
    (person : E)
    (actuallyRefers habituallyRefers treatsAsFinal seeksIndifferently : E → Prop)
    (orientation : habituallyRefers person ∧ ¬ actuallyRefers person)
    (limit : ¬ seeksIndifferently person)
    (finality : ∀ x, treatsAsFinal x → seeksIndifferently x)
    : habituallyRefers person ∧ ¬ actuallyRefers person ∧ ¬ treatsAsFinal person := ⟨orientation.1, orientation.2, fun h => limit (finality person h)⟩

/-- ST Suppl. 49.6. Spiritual disposition and ecclesial penalty (reply 4). -/
theorem temporary_unfitness_for_spiritual_exercise_does_not_identify_a_reported_restriction_as_excommunication
    (E : Type)
    (person : E)
    (temporarilyUnfit keptFromEntry excommunicated : E → Prop)
    (disposition : temporarilyUnfit person)
    (historicalDiscipline : ∀ x, temporarilyUnfit x → keptFromEntry x)
    (noPenalty : ¬ excommunicated person)
    : ¬ (∀ x, keptFromEntry x → excommunicated x) := fun h => noPenalty (h person (historicalDiscipline person disposition))

end Aquinas.Supplement
