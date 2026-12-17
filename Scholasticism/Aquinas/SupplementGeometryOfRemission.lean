import Scholasticism.Aquinas.SupplementAgentsAndSatisfaction

namespace Aquinas.Supplement

/-- ST Suppl. 71.5. The offering in 2 Maccabees 12 (objection 1). -/
theorem the_maccabean_case_requires_more_than_the_finding_of_objects_to_establish_unrepented_idolatry_at_death
    (E : Type)
    (soldier : E)
    (objectsFound unrepentedIdolatryAtDeath : E → Prop)
    (alternative : objectsFound soldier ∧ ¬ unrepentedIdolatryAtDeath soldier)
    : ¬ (∀ p, objectsFound p → unrepentedIdolatryAtDeath p) := fun h => alternative.2 (h soldier alternative.1)

/-- ST Suppl. 71.5. The language of mitigation in Lombard (objection 2). -/
theorem a_broader_sense_of_damnation_allows_mitigation_language_without_mitigation_of_final_penalty
    (E : Type)
    (purgation : E)
    (calledDamnation finalPenalty : E → Prop)
    (reading : calledDamnation purgation ∧ ¬ finalPenalty purgation)
    : ¬ (∀ p, calledDamnation p → finalPenalty p) := fun h => reading.2 (h purgation reading.1)

/-- ST Suppl. 71.5. The qualifier in Dionysius (objection 3). -/
theorem the_ability_to_pray_for_a_living_sinners_conversion_does_not_transfer_if_conversion_requires_wayfaring
    (E : Type)
    (living departed : E)
    (canChangeToGrace : E → Prop)
    (contrast : canChangeToGrace living ∧ ¬ canChangeToGrace departed)
    : living ≠ departed := fun h => contrast.2 (h ▸ contrast.1)

/-- ST Suppl. 71.5. The report concerning Macarius (objection 4). -/
theorem the_report_about_macarius_does_not_identify_every_comfort_with_a_reduction_in_penalty
    (E : Type)
    (reported : E)
    (occasionOfComfort reducedPenalty : E → Prop)
    (interpretation : occasionOfComfort reported ∧ ¬ reducedPenalty reported)
    : ¬ (∀ s, occasionOfComfort s → reducedPenalty s) := fun h => interpretation.2 (h reported interpretation.1)

/-- ST Suppl. 71.5. Gregory and Trajan in the reported narrative (objection 5). -/
theorem a_reported_remission_concerning_trajan_does_not_yield_a_general_rule_without_final_assignment_and_generalizability
    (E : Type)
    (trajan : E)
    (reportedRemission finallyAssigned : E → Prop)
    (alternative : reportedRemission trajan ∧ ¬ finallyAssigned trajan)
    : ¬ (∀ p, reportedRemission p → finallyAssigned p) := fun h => alternative.2 (h trajan alternative.1)

/-- ST Suppl. 71.5. Dionysius and the commentator (contrary argument 1). -/
theorem the_dionysian_constraint_on_hierarchical_prayer_excludes_a_request_that_would_contradict_the_divine_order
    (E : Type)
    (petition : E)
    (accordsWithOrder authorized : E → Prop)
    (hierarchicalRule : ∀ p, authorized p → accordsWithOrder p)
    (finalCase : ¬ accordsWithOrder petition)
    : ¬ authorized petition := fun h => finalCase (hierarchicalRule petition h)

/-- ST Suppl. 71.5. Gregory’s comparison with fallen angels (contrary argument 2). -/
theorem gregorys_argument_extends_the_same_reason_for_omitting_prayer_to_those_known_to_be_finally_assigned
    (E : Type)
    (persons angels : E)
    (knownFinal prayedForRemission : E → Prop)
    (knowledge : knownFinal persons ∧ knownFinal angels)
    (gregory : ∀ s, knownFinal s → ¬ prayedForRemission s)
    : ¬ prayedForRemission persons ∧ ¬ prayedForRemission angels := ⟨gregory persons knowledge.1, gregory angels knowledge.2⟩

/-- ST Suppl. 71.5. The Augustinian passage on the condition at death (contrary argument 3). -/
theorem the_augustinian_condition_on_faith_working_through_charity_excludes_the_final_case_under_the_contrarys_classification
    (E : Type)
    (finallyCondemned : E)
    (helps departedInCharity : E → Prop)
    (necessary : ∀ p, helps p → departedInCharity p)
    (classification : ¬ departedInCharity finallyCondemned)
    : ¬ helps finallyCondemned := fun h => classification (necessary finallyCondemned h)

/-- At stage n, the comparison uses the common denominator 4^(n+1). -/
theorem repeated_removal_of_a_quarter_of_the_remainder_leaves_a_positive_but_strictly_smaller_fraction_at_each_finite_step
    (n : Nat) : 0 < (3 : Nat) ^ n ∧ 3 ^ (n+1) < 4 * 3 ^ n := by
  have positive (k : Nat) : 0 < (3 : Nat) ^ k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Nat.pow_succ]
      omega
  constructor
  · exact positive n
  · rw [Nat.pow_succ]
    have := positive n
    omega

/-- ST Suppl. 71.5. How the author rejects three proposals (co.). -/
theorem neither_an_interruption_nor_a_reduced_penal_intensity_follows_under_the_authors_fixed_fault_premise
    (E : Type)
    (earlier later : E)
    (fault penalty : E → Nat)
    (fixed : fault earlier = fault later)
    (fixedMeasure : ∀ x y, fault x = fault y → penalty x = penalty y)
    (earlierPositive : 0 < penalty earlier)
    : 0 < penalty later ∧ ¬ penalty later < penalty earlier := by
  have same := fixedMeasure earlier later fixed
  omega

/-- ST Suppl. 71.5. Two readings of the soldiers’ conduct (reply 1). -/
theorem either_absence_of_idolatrous_intent_or_repentance_blocks_the_argument_to_unrepented_idolatry
    (E : Type)
    (soldiers : E)
    (idolatrous repented : E → Prop)
    (alternatives : ¬ idolatrous soldiers ∨ repented soldiers)
    : ¬ (idolatrous soldiers ∧ ¬ repented soldiers) := fun h => alternatives.elim (fun no => no h.1) (fun yes => h.2 yes)

/-- ST Suppl. 71.5. The scope of the word damnation (reply 2). -/
theorem full_and_partial_relief_are_both_possible_for_a_finite_purgatorial_debt
    (debt credit : Nat)
    (partialCredit : 0 < credit ∧ credit < debt)
    : debt - debt = 0 ∧ 0 < debt - credit ∧ debt - credit < debt := by omega

/-- ST Suppl. 71.5. Two comparisons between living and dead (reply 3). -/
theorem greater_need_and_a_greater_capacity_for_conversion_can_belong_to_different_recipients
    (needLiving needDead : Nat)
    (livingCanConvert deadCanConvert : Prop)
    (moreNeed : needLiving < needDead)
    (opportunity : livingCanConvert ∧ ¬ deadCanConvert)
    : needLiving < needDead ∧ livingCanConvert ∧ ¬ deadCanConvert := ⟨moreNeed, opportunity⟩

/-- ST Suppl. 71.5. The precise relief claimed in the Macarius story (reply 4). -/
theorem permission_to_see_other_sufferers_can_satisfy_an_immediate_wish_without_a_change_in_penal_measure
    (E : Type)
    (before after : E)
    (maySeeOthers : E → Prop)
    (penalMeasure : E → Nat)
    (emergent : ¬ maySeeOthers before ∧ maySeeOthers after)
    (unchanged : penalMeasure before = penalMeasure after)
    : before ≠ after ∧ penalMeasure before = penalMeasure after := ⟨fun h => emergent.1 (h ▸ emergent.2), unchanged⟩

/-- ST Suppl. 71.5. Trajan and the distinction between present and final judgment (reply 5). -/
theorem a_return_to_life_before_conversion_leaves_room_for_a_changed_present_sentence_without_reversing_a_final_assignment
    (returnToLife receivesGrace remission : Nat)
    (sequence : returnToLife < receivesGrace ∧ receivesGrace < remission)
    : returnToLife < remission := Nat.lt_trans sequence.1 sequence.2

/-- ST Suppl. 71.6. The scope of the Psalm’s inferi (objection 1). -/
theorem placing_purgatory_under_a_broad_regional_name_does_not_transmit_a_rule_limited_to_the_final_penal_state
    (E : Type)
    (purgatory : E)
    (calledInferi final : E → Prop)
    (distinction : calledInferi purgatory ∧ ¬ final purgatory)
    : ¬ (∀ x, calledInferi x → final x) := fun h => distinction.2 (h purgatory distinction.1)

/-- ST Suppl. 71.6. A finite punishment and the demand of justice (objection 2). -/
theorem complete_discharge_of_a_finite_debt_does_not_show_that_no_payment_was_made
    (debt substitutedPayment : Nat)
    (settled : substitutedPayment = debt)
    (positive : 0 < debt)
    : debt - substitutedPayment = 0 ∧ 0 < substitutedPayment := by omega

/-- ST Suppl. 71.6. Must purification occur in the beneficiary? (objection 3). -/
theorem a_change_of_liability_is_a_change_concerning_the_recipient_even_when_another_person_supplies_the_payment
    (debt paid : Nat)
    (meaningful : 0 < paid ∧ paid ≤ debt)
    : debt - paid < debt := by omega

/-- ST Suppl. 71.6. An instruction fulfilled too late (objection 4). -/
theorem a_delayed_executor_cannot_deliver_a_performed_works_effect_while_it_is_needed_if_it_is_performed_only_after_release
    (ordered released executed : Nat)
    (times : ordered < released ∧ released < executed)
    : ¬ executed ≤ released ∧ ordered < executed := by omega

/-- ST Suppl. 71.6. The intermediate cases in Lombard (contrary argument 1). -/
theorem the_augustinian_condition_and_the_articles_identification_of_the_purgatorial_case_yield_a_recipient_of_suffrage
    (E : Type)
    (recipient : E)
    (intermediate canBenefit : E → Prop)
    (lombardReading : ∀ p, intermediate p → canBenefit p)
    (caseApplies : intermediate recipient)
    : canBenefit recipient := lombardReading recipient caseApplies

/-- ST Suppl. 71.6. The prayer in Ecclesiastical Hierarchy (contrary argument 2). -/
theorem holy_living_and_remaining_stains_can_jointly_identify_the_objects_of_the_priests_intercession
    (E : Type)
    (recipient : E)
    (livedWell remainingStain prayedFor : E → Prop)
    (dionysius : ∀ p, livedWell p → remainingStain p → prayedFor p)
    (caseApplies : livedWell recipient ∧ remainingStain recipient)
    : prayedFor recipient := dionysius recipient caseApplies.1 caseApplies.2

/-- ST Suppl. 71.6. What remains of the satisfaction (co.). -/
theorem the_unfinished_portion_of_satisfaction_is_reduced_by_a_credit_accepted_from_another_and_extinguished_when_that_credit_covers_it
    (owed alreadyPaid furtherCredit : Nat)
    (unfinished : alreadyPaid < owed)
    (adequateCredit : owed - alreadyPaid ≤ furtherCredit)
    : 0 < owed - alreadyPaid ∧ (owed - alreadyPaid) - furtherCredit = 0 := by omega

/-- ST Suppl. 71.6. A final assignment, a sentence and the divine counsel (reply 1). -/
theorem a_changed_announcement_and_an_unchanged_governing_plan_can_have_distinct_subjects
    (E : Type)
    (before after : E)
    (sentence plan : E → Nat)
    (change : sentence before ≠ sentence after)
    (providence : plan before = plan after)
    : ¬ (∀ x y, sentence x ≠ sentence y → plan x ≠ plan y) := fun h => h before after change providence

/-- ST Suppl. 71.6. The debt can be fully paid (reply 2). -/
theorem extinction_after_substituted_satisfaction_keeps_the_credited_payment_positive
    (debt credit : Nat)
    (positive : 0 < debt)
    (sufficient : debt ≤ credit)
    : debt - credit = 0 ∧ 0 < credit := by omega

/-- ST Suppl. 71.6. The object of purification (reply 3). -/
theorem removing_the_residual_liability_removes_an_impediment_to_glory_when_that_liability_is_its_only_ground
    (E : Type)
    (soul : E)
    (outstanding impeded : E → Prop)
    (measure : ∀ s, impeded s → outstanding s)
    (discharge : ¬ outstanding soul)
    : ¬ impeded soul := fun h => discharge (measure soul h)

/-- ST Suppl. 71.6. Three sources of efficacy at two dates (reply 4). -/
theorem the_ordering_agent_and_the_executor_may_contribute_at_distinct_times_with_release_between_them
    (instruction release execution : Nat)
    (timing : instruction < release ∧ release < execution)
    : instruction < execution ∧ ¬ execution ≤ release := by omega

end Aquinas.Supplement
