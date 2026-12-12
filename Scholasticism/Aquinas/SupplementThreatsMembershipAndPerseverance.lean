import Scholasticism.Aquinas.SupplementDurationIntensityAndRestoration

import Scholasticism.Aquinas.DegreesOfProphecy
import Scholasticism.Lombard.EucharisticSignsAndParticipationArguments

namespace Aquinas.Supplement

/-- ST Suppl. 99.3, arg. 1 The Spirit in Genesis 6. -/
theorem the_reading_of_genesis_reaches_every_individual_only_if_the_temporal_limit_is_distributed_to_each_person
    (Kind : Type)
    (human endsAnger endsPenalty : Kind → Prop)
    (scope : ∀ k, human k → endsAnger k)
    (identity : ∀ k, endsAnger k → endsPenalty k)
    : ∀ k, human k → endsPenalty k := fun k h => identity _ (scope _ h)

/-- ST Suppl. 99.3, arg. 2 Charity in the saints. -/
theorem the_argument_from_intercession_to_release_needs_a_future_petition_in_addition_to_its_efficacy
    (presentCharity futurePetition release : Prop)
    (charity : presentCharity)
    (extension : presentCharity → futurePetition)
    (efficacy : futurePetition → release)
    : release := efficacy (extension charity)

/-- ST Suppl. 99.3, arg. 3 Nineveh’s threatened destruction. -/
theorem a_true_threat_can_be_conditional_without_becoming_an_unconditional_forecast

    : ∃ ruin : Bool → Bool, (∀ persists, persists = true → ruin persists = true) ∧ ¬ (∀ persists, ruin persists = true) := Aquinas.DegreesOfProphecy.a_true_conditional_warning_need_not_be_an_unconditional_forecast

/-- ST Suppl. 99.3, arg. 4 The interrogative psalm. -/
theorem reading_the_psalms_question_as_a_universal_denial_of_everlasting_anger_requires_a_correspondence_with_all_penalty
    (perpetualAnger perpetualPenalty : Prop)
    (psalm : ¬ perpetualAnger)
    (correspondence : perpetualPenalty → perpetualAnger)
    : ¬ perpetualPenalty := fun h => psalm (correspondence h)

/-- ST Suppl. 99.3, arg. 5 The Isaiah gloss’s hypothesis. -/
theorem an_if_clause_about_all_human_souls_does_not_independently_assert_that_its_antecedent_occurs
    (humanRest excludedRest : Prop)
    (gloss : humanRest → ¬ excludedRest)
    (qualification : ¬ humanRest)
    : (humanRest → ¬ excludedRest) ∧ ¬ humanRest := ⟨gloss,qualification⟩

/-- ST Suppl. 99.3, s. c. 1 One adjective in Matthew 25. -/
theorem the_parallel_terms_in_matthew_transfer_permanence_only_on_a_common_temporal_reading
    (lifeEnds penaltyEnds : Prop)
    (commonSense : penaltyEnds → lifeEnds)
    (promise : ¬ lifeEnds)
    : ¬ penaltyEnds := fun h => promise (commonSense h)

/-- ST Suppl. 99.3, s. c. 2 Death and the angelic fall. -/
theorem damascenes_comparison_yields_irreparability_for_a_human_only_if_death_shares_the_relevant_fixity_of_the_angelic_fall
    (Person : Type)
    (human : Person)
    (terminal fixed restored : Person → Prop)
    (death : terminal human)
    (analogy : ∀ p, terminal p → fixed p)
    (fixation : ∀ p, fixed p → ¬ restored p)
    : ¬ restored human := fixation _ (analogy _ death)

/-- ST Suppl. 99.3, co. The proposed human exception. -/
theorem the_objection_to_universal_human_release_uses_an_instance_dying_without_charity_and_the_stipulated_fixity
    (Person : Type)
    (human : Person)
    (diesWithoutCharity fixed released : Person → Prop)
    (caseGiven : diesWithoutCharity human)
    (analogy : ∀ p, diesWithoutCharity p → fixed p)
    (remains : ∀ p, fixed p → ¬ released p)
    : ¬ (∀ p, released p) := fun all => the_analogy_with_the_angelic_fall_depends_on_a_shared_fixity_of_choice _ _ _ _ _ caseGiven analogy remains (all _)

/-- ST Suppl. 99.3, ad 1 Genesis and the reconciliation in Christ. -/
theorem a_reconciliation_made_available_to_the_human_kind_does_not_identically_describe_every_members_response
    (Person : Type)
    (person : Person)
    (offered participates reconciled : Person → Prop)
    (common : offered person)
    (refusal : ¬ participates person)
    (requirement : ∀ p, reconciled p → participates p)
    : offered person ∧ ¬ reconciled person := ⟨common,fun h => refusal (requirement _ h)⟩

/-- ST Suppl. 99.3, ad 2 The time of intercession. -/
theorem prayer_for_conversion_depends_on_the_continuing_possibility_of_its_object
    (Kind : Type)
    (finalCase : Kind)
    (canConvert petition : Kind → Prop)
    (closed : ¬ canConvert finalCase)
    (objectRequired : ∀ k, petition k → canConvert k)
    : ¬ petition finalCase := fun h => closed (objectRequired _ h)

/-- ST Suppl. 99.3, ad 3 Two descriptions of Nineveh. -/
theorem one_city_can_remain_in_its_buildings_while_its_previous_moral_order_is_overturned
    (Kind : Type)
    (walls practices : Kind)
    (preserved : Kind → Prop)
    (nineveh : preserved walls ∧ ¬ preserved practices)
    : walls ≠ practices ∧ ¬ (∀ k, preserved k) := ⟨fun h => nineveh.2 (h ▸ nineveh.1),fun all => nineveh.2 (all _)⟩

/-- ST Suppl. 99.3, ad 4 Two readings of the psalm. -/
theorem mercy_during_an_existing_penalty_can_lessen_its_measure_without_ending_it
    (penalty : Nat → Nat)
    (desert : Nat)
    (continues : ∀ t, 0 < penalty t)
    (lowered : ∀ t, penalty t < desert)
    : (∀ t, penalty t < desert) ∧ ¬ (∃ t, penalty t = 0) := a_penalty_below_desert_at_every_stage_need_not_ever_reach_zero penalty desert continues lowered

/-- ST Suppl. 99.3, ad 5 The rhetoric of the gloss. -/
theorem an_impossible_antecedent_cannot_supply_a_conclusion_that_a_prophetic_figure_was_asserted_to_occur
    (supposition consequent : Prop)
    (impossible : ¬ supposition)
    : supposition → consequent := fun h => (impossible h).elim

/-- ST Suppl. 99.4, arg. 1 Mark 16 and the class of recipients. -/
theorem a_promise_to_those_who_believe_and_are_baptized_extends_to_all_christians_only_under_the_stated_membership_criterion
    (Person : Type)
    (christian believes baptized saved : Person → Prop)
    (classRule : ∀ p, christian p → believes p ∧ baptized p)
    (mark : ∀ p, believes p → baptized p → saved p)
    : ∀ p, christian p → saved p := fun p h => mark _ (classRule _ h).1 (classRule _ h).2

/-- ST Suppl. 99.4, arg. 2 Eating and drinking in John 6. -/
theorem johns_promise_extends_to_all_who_receive_the_rite_only_if_the_promised_mode_is_the_outward_receiving
    (Person : Type)
    (receives shares life : Person → Prop)
    (identification : ∀ p, receives p → shares p)
    (john : ∀ p, shares p → life p)
    : ∀ p, receives p → life p := fun p h => john _ (identification _ h)

/-- ST Suppl. 99.4, arg. 3 Fire and the foundation in 1 Corinthians 3. -/
theorem pauls_image_of_a_surviving_builder_requires_a_definition_of_the_foundation_that_remains
    (Person : Type)
    (onceBelieved foundation saved : Person → Prop)
    (identification : ∀ p, onceBelieved p → foundation p)
    (paul : ∀ p, foundation p → saved p)
    : ∀ p, onceBelieved p → saved p := fun p h => paul _ (identification _ h)

/-- ST Suppl. 99.4, s. c. 1 1 Corinthians 6. -/
theorem a_christian_falling_under_the_pauline_exclusion_is_a_counterexample_to_immunity_by_name_alone
    (Person : Type)
    (person : Person)
    (christian unjust admitted : Person → Prop)
    (caseGiven : christian person ∧ unjust person)
    (text : ∀ p, unjust p → ¬ admitted p)
    : ¬ (∀ p, christian p → admitted p) := fun all => text _ caseGiven.2 (all _ caseGiven.1)

/-- ST Suppl. 99.4, s. c. 2 Having known the way and turning back. -/
theorem the_comparison_in_second_peter_requires_a_rule_relating_worse_condition_to_the_proposed_exemption
    (unacquainted abandoned : Nat)
    (exempt : Nat → Prop)
    (rank : unacquainted < abandoned)
    (base : ¬ exempt unacquainted)
    (comparison : ∀ x y, x < y → exempt y → exempt x)
    : ¬ exempt abandoned := fun h => base (comparison _ _ rank h)

/-- ST Suppl. 99.4, co. Outward reception, former adherence and perseverance in profession. -/
theorem three_ever_narrower_membership_tests_have_distinct_counterexamples
    (Person : Type)
    (first second third : Person)
    (receives believedProfession continues charity : Person → Prop)
    (outward : receives first ∧ ¬ believedProfession first)
    (departed : believedProfession second ∧ ¬ continues second)
    (lastCase : continues third ∧ ¬ charity third)
    : ¬ (∀ p, receives p → believedProfession p) ∧ ¬ (∀ p, believedProfession p → continues p) ∧ ¬ (∀ p, continues p → charity p) := ⟨fun all => outward.2 (all _ outward.1),fun all => departed.2 (all _ departed.1),fun all => lastCase.2 (all _ lastCase.1)⟩

/-- ST Suppl. 99.4, ad 1 The Markan promise under its proposed reading. -/
theorem interpreting_saving_faith_as_formed_by_charity_blocks_the_inference_from_profession_alone
    (Person : Type)
    (believer : Person)
    (professes loves immune : Person → Prop)
    (profession : professes believer)
    (defect : ¬ loves believer)
    (requirement : ∀ p, immune p → loves p)
    : professes believer ∧ ¬ immune believer := profession_of_faith_does_not_supply_a_missing_condition_of_charity _ _ _ _ _ profession defect requirement

/-- ST Suppl. 99.4, ad 2 Sacramental and spiritual reception. -/
theorem lombards_distinction_between_the_contained_body_and_the_signified_union_limits_the_scope_of_the_eucharistic_promise
    (Kind : Type)
    (body unity : Kind)
    (signifies contains receives : Kind → Prop)
    (bodilySign : signifies body)
    (presence : contains body)
    (ecclesial : signifies unity)
    (uncontained : ¬ contains unity)
    (underSpecies : ∀ k, contains k → receives k)
    (discord : ¬ receives unity)
    : (receives body ∧ body ≠ unity) ∧ ¬ (∀ k, signifies k → receives k) := Lombard.an_unworthy_communicant_can_receive_the_contained_body_while_lacking_the_signified_union body unity signifies contains receives bodilySign presence ecclesial uncontained underSpecies discord

/-- ST Suppl. 99.4, ad 3 The material above the foundation. -/
theorem retaining_the_foundation_can_coexist_with_a_purifying_loss_of_what_was_built
    (foundation lesserFault loss saved : Prop)
    (caseGiven : foundation ∧ lesserFault)
    (purifies : lesserFault → loss)
    (promise : foundation → saved)
    : loss ∧ saved := ⟨purifies caseGiven.2,promise caseGiven.1⟩

end Aquinas.Supplement
