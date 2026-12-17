import Scholasticism.Aquinas.SupplementScopeOfRenewal

namespace Aquinas.Supplement

/-- ST Suppl. 74.7. The list in Augustine, City of God XX.30 (objection 1). -/
theorem a_list_placing_conflagration_after_separation_implies_chronological_priority_only_if_its_order_is_temporal
    (separation fire : Nat)
    (date : Nat → Nat)
    (listed : separation < fire)
    (chronological : ∀ i j, i < j → date i < date j)
    : date separation < date fire := chronological separation fire listed

/-- ST Suppl. 74.7. Augustine on the passing of the world’s figure (objection 2). -/
theorem a_literal_temporal_reading_of_augustines_second_sequence_places_the_loss_of_the_worlds_figure_after_judgment
    (verdict punishment change : Nat)
    (sequence : verdict ≤ punishment ∧ punishment < change)
    : verdict < change := by omega

/-- ST Suppl. 74.7. Those remaining alive in 1 Thessalonians 4 (objection 3). -/
theorem a_universal_death_before_the_advent_and_survival_without_interruption_until_that_advent_cannot_both_hold
    (E : Type)
    (witness : E)
    (diesBefore continuouslyAlive : E → Prop)
    (survivor : continuouslyAlive witness)
    (continuity : ∀ x, continuouslyAlive x → ¬ diesBefore x)
    : ¬ (∀ x, diesBefore x) := fun h => continuity witness survivor (h witness)

/-- ST Suppl. 74.7. Execution and judgment (objection 4). -/
theorem classifying_every_operation_of_the_fire_as_execution_of_a_verdict_would_place_every_operation_after_the_verdict
    (E : Type)
    (purgation : E)
    (executes : E → Prop)
    (date : E → Nat)
    (verdict : Nat)
    (broadClassification : executes purgation)
    (order : ∀ x, executes x → verdict < date x)
    : verdict < date purgation := order purgation broadClassification

/-- ST Suppl. 74.7. Psalm 96:3 on what goes before (contrary argument 1). -/
theorem the_psalms_preceding_fire_supplies_the_earlier_order_on_the_reading_of_the_advent_as_judgment
    (fire advent verdict : Nat)
    (psalm : fire < advent)
    (interpretation : advent = verdict)
    : fire < verdict := by omega

/-- ST Suppl. 74.7. The risen witnesses and the condition of undergoing purification (contrary argument 2). -/
theorem a_purification_requiring_passibility_precedes_the_resurrection_of_impassible_bodies_and_hence_the_judgment
    (purge rise verdict : Nat)
    (passibilityLimit : purge < rise)
    (witnesses : rise < verdict)
    : purge < verdict := Nat.lt_trans passibilityLimit witnesses

/-- ST Suppl. 74.7. Two operations on opposite sides of judgment (co.). -/
theorem preparation_precedes_judgment_through_renewal_glorification_and_resurrection_while_execution_follows_the_sentence
    (preparation renewal glorification resurrection verdict execution : Nat)
    (disposition : preparation < renewal)
    (correspondence : renewal = glorification)
    (commonRising : glorification = resurrection)
    (thessalonians : resurrection < verdict)
    (sentence : verdict < execution)
    : preparation < verdict ∧ verdict < execution ∧ preparation < execution := by omega

/-- ST Suppl. 74.7. The epistemic force of Augustine’s list (reply 1). -/
theorem a_belief_about_each_listed_event_does_not_settle_the_order_when_two_time_assignments_are_compatible_with_that_belief
    (E : Type)
    (one other : E)
    (target occurs : E → Prop)
    (timeA timeB : E → Nat)
    (credal : ∀ x, target x → occurs x)
    (listed : target one ∧ target other)
    (estimates : timeA one < timeA other ∧ timeB other < timeB one)
    : (occurs one ∧ occurs other) ∧ ¬ (timeB one < timeB other) := by
  refine ⟨⟨credal one listed.1, credal other listed.2⟩, ?_⟩
  exact Nat.not_lt_of_ge (Nat.le_of_lt estimates.2)

/-- ST Suppl. 74.7. The endpoint of remaining alive (reply 3). -/
theorem a_person_alive_at_the_beginning_can_die_before_the_later_judgment_and_thus_fall_under_the_universal_resurrection
    (start death resurrection verdict : Nat)
    (atBeginning : start ≤ death)
    (universalRising : death < resurrection)
    (later : resurrection < verdict)
    : start < verdict ∧ death < verdict := by omega

/-- ST Suppl. 74.8. A proposed definition of consumption (objection 1). -/
theorem equating_consumption_with_annihilation_would_exclude_the_continued_bodies_of_the_wicked_from_consumption
    (E : Type)
    (body : E)
    (consumed persists : E → Prop)
    (lasting : persists body)
    (objector : ∀ x, consumed x → ¬ persists x)
    : ¬ consumed body := fun h => objector body h lasting

/-- ST Suppl. 74.8. The objection from a common physical outcome (objection 2). -/
theorem if_consumption_simply_means_reduction_to_ashes_then_shared_reduction_places_both_groups_under_the_same_name
    (E : Type)
    (just unjust : E)
    (ashes consumed : E → Prop)
    (naturalEffect : ashes just ∧ ashes unjust)
    (definitionOfTerm : ∀ x, ashes x → consumed x)
    : consumed just ∧ consumed unjust := ⟨definitionOfTerm just naturalEffect.1, definitionOfTerm unjust naturalEffect.2⟩

/-- ST Suppl. 74.8. An argument from greater exposure (objection 3). -/
theorem an_a_fortiori_rule_about_degrees_of_disorder_would_imply_purification_of_bodily_as_well_as_external_elements
    (inner outer : Nat)
    (requiresCleansing : Nat → Prop)
    (comparative : outer ≤ inner)
    (externalCase : requiresCleansing outer)
    (monotone : ∀ i j, i ≤ j → requiresCleansing i → requiresCleansing j)
    : requiresCleansing inner := monotone outer inner comparative externalCase

/-- ST Suppl. 74.8. Wayfarers and the range of natural action (objection 4). -/
theorem equal_natural_action_entails_equal_total_effect_only_if_every_effect_in_the_case_is_exclusively_natural
    (E : Type)
    (just unjust : E)
    (naturalEffect totalEffect : E → Nat)
    (sameNature : naturalEffect just = naturalEffect unjust)
    (exhaustive : ∀ x, totalEffect x = naturalEffect x)
    : totalEffect just = totalEffect unjust := (exhaustive just).trans (sameNature.trans (exhaustive unjust).symm)

/-- ST Suppl. 74.8. Shortness and sufficiency (objection 5). -/
theorem a_short_time_can_imply_insufficient_purification_only_if_the_rate_of_discharge_is_also_bounded
    (duration rate debt : Nat)
    (limit : duration * rate < debt)
    : ¬ debt ≤ duration * rate := by omega

/-- ST Suppl. 74.8. Shared natural effect and distinct effects of judicial agency (co.). -/
theorem a_common_physical_outcome_is_consistent_with_three_distinct_experiential_cases_before_judgment
    (E : Type)
    (innocent cleansed wicked : E)
    (ashes feelsPain : E → Prop)
    (common : ashes innocent ∧ ashes cleansed ∧ ashes wicked)
    (cases : ¬ feelsPain innocent ∧ feelsPain cleansed ∧ feelsPain wicked)
    : (∃ x, ashes x ∧ ¬ feelsPain x) ∧ (∃ x, ashes x ∧ feelsPain x) ∧ ashes wicked := ⟨⟨innocent, common.1, cases.1⟩, ⟨cleansed, common.2.1, cases.2.1⟩, common.2.2⟩

/-- ST Suppl. 74.8. A qualified meaning of consumption (reply 1). -/
theorem continued_existence_of_ashes_is_a_counterexample_to_identifying_disintegration_with_annihilation
    (E : Type)
    (body : E)
    (reduced annihilated : E → Prop)
    (reading : reduced body ∧ ¬ annihilated body)
    : ¬ (∀ x, reduced x → annihilated x) := fun h => reading.2 (h body reading.1)

/-- ST Suppl. 74.8. The scope of Daniel’s furnace (reply 2). -/
theorem the_daniel_example_can_share_absence_of_pain_with_another_case_without_sharing_bodily_preservation
    (E : Type)
    (children innocent : E)
    (painful intact : E → Prop)
    (daniel : ¬ painful children ∧ intact children)
    (qualifiedAnalogy : ¬ painful innocent ∧ ¬ intact innocent)
    : (¬ painful children ∧ ¬ painful innocent) ∧ ¬ (∀ x, ¬ painful x → intact x) := ⟨⟨daniel.1, qualifiedAnalogy.1⟩, fun h => qualifiedAnalogy.2 (h innocent qualifiedAnalogy.1)⟩

/-- ST Suppl. 74.8. Purification of the elect’s bodily elements (reply 3). -/
theorem purification_without_pain_in_one_elect_body_suffices_to_defeat_the_assumption_that_pain_is_intrinsic_to_all_material_purification
    (E : Type)
    (recipient : E)
    (purified pain : E → Prop)
    (caseAllowed : purified recipient ∧ ¬ pain recipient)
    : ¬ (∀ x, purified x → pain x) := fun h => caseAllowed.2 (h recipient caseAllowed.1)

/-- ST Suppl. 74.8. Three reasons for the short interval (reply 5). -/
theorem a_larger_rate_can_complete_in_one_interval_what_a_smaller_rate_requires_several_intervals_to_complete
    (remaining : Nat)
    (positive : 1 < remaining)
    : 1 * remaining = remaining ∧ 1 * 1 < remaining := by omega

/-- ST Suppl. 74.9. Two fires in the gloss (objection 1). -/
theorem different_functions_imply_different_instruments_only_under_a_one_function_per_instrument_rule
    (E : Type)
    (earlier later : E)
    (role : E → Nat)
    (difference : role earlier ≠ role later)
    : earlier ≠ later := fun h => difference (congrArg role h)

/-- ST Suppl. 74.9. The proposed reward for service (objection 2). -/
theorem a_rule_forbidding_any_descent_of_a_rewarded_instrument_would_exclude_descent_only_under_that_rule
    (E : Type)
    (fire : E)
    (rewarded whollyDescends : E → Prop)
    (service : rewarded fire)
    (allegedConflict : ∀ x, rewarded x → ¬ whollyDescends x)
    : ¬ whollyDescends fire := allegedConflict fire service

/-- ST Suppl. 74.9. Matthew 25:41 and Isaiah 30:33 (objection 3). -/
theorem an_earlier_preparation_and_a_later_origin_distinguish_the_two_media_without_excluding_their_subsequent_combination
    (E : Type)
    (prepared generated : E)
    (begins : E → Nat)
    (timing : begins prepared < begins generated)
    : prepared ≠ generated := fun h => (Nat.ne_of_lt timing) (congrArg begins h)

/-- ST Suppl. 74.9. The second clause of Psalm 96:3 (contrary argument 1). -/
theorem identifying_the_psalms_preceding_fire_with_the_fire_around_the_enemies_transfers_the_second_function
    (E : Type)
    (precedes enemiesFire : E)
    (surroundsEnemies : E → Prop)
    (psalm : surroundsEnemies enemiesFire)
    (referent : precedes = enemiesFire)
    : surroundsEnemies precedes := referent.symm ▸ psalm

/-- ST Suppl. 74.9. Two glosses on Daniel 7:9–10 (contrary argument 2). -/
theorem the_two_glosses_on_daniel_support_two_functions_of_one_subject_under_their_proposed_coreference
    (E : Type)
    (river flame : E)
    (purifies punishes : E → Prop)
    (daniel : purifies flame ∧ punishes river)
    (coreference : river = flame)
    : purifies river ∧ punishes river := ⟨coreference.symm ▸ daniel.1, daniel.2⟩

/-- ST Suppl. 74.9. A separation by aspects (co.). -/
theorem opposite_destinations_for_the_luminous_and_the_coarse_aspects_exclude_the_descent_of_every_aspect_of_the_fire
    (E : Type)
    (light coarse : E)
    (belongs descends remainsAbove : E → Prop)
    (partition : belongs light ∧ belongs coarse)
    (routes : remainsAbove light ∧ descends coarse)
    (disjoint : ∀ x, remainsAbove x → ¬ descends x)
    : (∃ x, belongs x ∧ descends x) ∧ ¬ (∀ x, belongs x → descends x) := ⟨⟨coarse, partition.2, routes.2⟩, fun h => disjoint light routes.1 (h light partition.1)⟩

/-- ST Suppl. 74.9. What reward means in this comparison (reply 2). -/
theorem removing_the_coarse_part_need_not_remove_the_luminous_part_when_their_destinations_differ
    (E : Type)
    (coarse luminous : E)
    (removed : E → Prop)
    (separation : removed coarse ∧ ¬ removed luminous)
    : coarse ≠ luminous ∧ ¬ (∀ x, removed x) := ⟨fun h => separation.2 (h ▸ separation.1), fun h => separation.2 (h luminous)⟩

/-- ST Suppl. 74.9. Something added to what was already prepared (reply 3). -/
theorem adding_a_later_positive_contribution_is_consistent_with_a_positive_quantity_prepared_from_the_beginning
    (prepared added : Nat)
    (prior : 0 < prepared)
    (increment : 0 < added)
    : 0 < prepared ∧ prepared < prepared + added := by omega

end Aquinas.Supplement
