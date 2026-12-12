import Scholasticism.Aquinas.SupplementDescriptionOfAnObjectAndComparativePreference

import Scholasticism.Aquinas.ObjectsOfInjuriousSpeechDisputed
import Scholasticism.Aquinas.ReflectiveKnowledge
import Scholasticism.Lombard.DegreesOfBeatitudeAndFinalWillArguments

namespace Aquinas.Supplement

/-- ST Suppl. 98.6, arg. 1 The argument from the Master. -/
theorem the_continuation_of_ill_will_requires_a_rule_invariant_across_states_to_generate_new_demerit
    (Kind : Type)
    (act : Kind)
    (illWill newlyEarned : Kind → Prop)
    (continues : illWill act)
    (unchanged : ∀ k, illWill k → newlyEarned k)
    : newlyEarned act := unchanged _ continues

/-- ST Suppl. 98.6, arg. 2 The serpent in Genesis. -/
theorem transferring_the_serpents_case_to_a_human_requires_an_analogy_covering_the_later_operation
    (Kind : Type)
    (serpent human : Kind)
    (leads incurs : Kind → Prop)
    (genesis : leads serpent)
    (analogy : leads serpent → leads human)
    (order : ∀ k, leads k → incurs k)
    : incurs human := order _ (analogy genesis)

/-- ST Suppl. 98.6, arg. 3 Aristotle’s case of intoxication. -/
theorem self_caused_necessity_can_keep_an_act_imputable_without_yet_establishing_a_new_postmortem_award
    (priorVoluntary laterNecessary attributable : Prop)
    (history : priorVoluntary ∧ laterNecessary)
    (continuing : priorVoluntary → laterNecessary → attributable)
    : attributable := continuing history.1 history.2

/-- ST Suppl. 98.6, s. c. 1 Punishment and fault. -/
theorem classifying_obstinacy_as_an_existing_penalty_excludes_new_demerit_if_the_two_roles_cannot_coincide
    (Kind : Type)
    (act : Kind)
    (penalty freshGround : Kind → Prop)
    (obstinacy : penalty act)
    (division : ∀ k, penalty k → ¬ freshGround k)
    : ¬ freshGround act := division _ obstinacy

/-- ST Suppl. 98.6, s. c. 2 The consummation of the two cities. -/
theorem the_absence_of_any_further_award_at_the_final_term_excludes_new_merit_or_demerit
    (Kind : Type)
    (last : Kind)
    (subsequent merit demerit : Kind → Prop)
    (settled : ¬ subsequent last)
    (reward : ∀ k, merit k → subsequent k)
    (penalty : ∀ k, demerit k → subsequent k)
    : ¬ merit last ∧ ¬ demerit last := merit_or_demerit_requires_a_further_award_still_to_be_received _ _ _ _ _ settled reward penalty

/-- ST Suppl. 98.6, co. The two times and two kinds of award. -/
theorem final_closure_of_both_awards_differs_from_intermediate_closure_of_the_principal_award_only
    (intermediatePrincipal finalPrincipal intermediateSecondary finalSecondary : Nat)
    (essential : intermediatePrincipal = finalPrincipal)
    (increase : intermediateSecondary < finalSecondary)
    : intermediatePrincipal = finalPrincipal ∧ intermediateSecondary ≠ finalSecondary := ⟨essential,Nat.ne_of_lt increase⟩

/-- ST Suppl. 98.6, co. The later Summa on an increased secondary effect. -/
theorem the_later_summa_can_allow_an_increase_of_secondary_joy_without_a_new_act_of_meriting
    (Kind : Type)
    (event : Kind)
    (expresses inWay newDemerit secondaryIncrease : Kind → Prop)
    (act : expresses event)
    (settled : ¬ inWay event)
    (condition : ∀ k, newDemerit k → inWay k)
    (effect : secondaryIncrease event)
    : (∃ k, expresses k ∧ ¬ newDemerit k) ∧ ¬ (∀ k, secondaryIncrease k → newDemerit k) := ⟨Aquinas.ObjectsOfInjuriousSpeechDisputed.wrongful_expression_and_newly_acquired_demerit_are_distinct_when_the_state_of_meriting_has_ended expresses inWay newDemerit event act settled condition,fun h => settled (condition _ (h _ effect))⟩

/-- ST Suppl. 98.6, co. The two readings in Lombard IV.50.1. -/
theorem lombards_two_names_for_the_persistent_will_leave_the_temporal_condition_on_earning_unchanged
    (Person Kind : Type)
    (lost : Person)
    (one two : Kind)
    (calledSin : Kind → Prop)
    (regrets corrects penalty wayfarer earns : Person → Prop)
    (firstReading : ¬ calledSin one)
    (otherReading : calledSin two)
    (regret : regrets lost)
    (fixed : ¬ corrects lost)
    (state : penalty lost)
    (finality : ¬ wayfarer lost)
    (time : ∀ p, earns p → wayfarer p)
    : one ≠ two ∧ (regrets lost ∧ ¬ corrects lost) ∧ (penalty lost ∧ ¬ earns lost) := Lombard.the_two_readings_of_the_persistent_will_agree_on_penalty_and_exclude_a_new_merit_of_punishment lost one two calledSin regrets corrects penalty wayfarer earns firstReading otherReading regret fixed state finality time

/-- ST Suppl. 98.6, ad 1 An upper bound on a bad outcome. -/
theorem attaining_the_worst_admitted_state_can_end_further_decline_without_counting_as_an_advantage
    (earlier last : Nat)
    (admissible : Nat → Prop)
    (loss : earlier < last)
    (ceiling : ∀ x, admissible x → x ≤ last)
    : earlier < last ∧ ¬ (∃ x, admissible x ∧ last < x) := ⟨loss,fun ⟨x,h,above⟩ => (Nat.not_le_of_lt above) (ceiling _ h)⟩

/-- ST Suppl. 98.6, ad 2 The limited comparison with demons. -/
theorem a_secondary_effect_grounded_in_an_angelic_ministry_cannot_be_transferred_to_every_departed_human
    (Kind : Type)
    (human demon : Kind)
    (ministry secondaryOnThisGround : Kind → Prop)
    (roles : ministry demon ∧ ¬ ministry human)
    (ground : ∀ k, secondaryOnThisGround k → ministry k)
    : ministry demon ∧ ¬ secondaryOnThisGround human := ⟨roles.1,fun h => roles.2 (ground _ h)⟩

/-- ST Suppl. 98.6, ad 3 Tracing responsibility to an earlier choice. -/
theorem attribution_to_an_earlier_voluntary_cause_and_absence_of_new_acquisition_are_compatible
    (Kind : Type)
    (prior later : Kind)
    (attributable newDemerit : Kind → Prop)
    (earlierAct : attributable prior)
    (finality : ¬ newDemerit later)
    : attributable prior ∧ ¬ newDemerit later := ⟨earlierAct,finality⟩

/-- ST Suppl. 98.7, arg. 1 Scientific contemplation and pleasure. -/
theorem the_absence_of_delight_excludes_actual_reflection_only_if_reflecting_always_causes_delight
    (Kind : Type)
    (considers delights : Kind → Prop)
    (alwaysPleasant : ∀ k, considers k → delights k)
    (state : ∀ k, ¬ delights k)
    : ∀ k, ¬ considers k := fun k h => state _ (alwaysPleasant _ h)

/-- ST Suppl. 98.7, arg. 2 The comparison with distraction in life. -/
theorem the_distraction_argument_requires_the_same_dependence_of_attention_on_bodily_pain_in_both_states
    (pain distracted considers : Prop)
    (suffering : pain)
    (transfer : pain → distracted)
    (impediment : distracted → ¬ considers)
    : ¬ considers := impediment (transfer suffering)

/-- ST Suppl. 98.7, arg. 3 Aristotle on time and forgetting. -/
theorem elapsed_time_can_force_forgetting_only_if_the_relevant_change_occurs_during_it
    (duration change forgets : Prop)
    (time : duration)
    (bridge : duration → change)
    (cause : change → forgets)
    : forgets := cause (bridge time)

/-- ST Suppl. 98.7, s. c. 1 The rich man’s remembrance. -/
theorem lukes_command_to_remember_supposes_access_to_at_least_one_former_good
    (Kind : Type)
    (oldGood : Kind)
    (recalled fromLife : Kind → Prop)
    (passage : recalled oldGood ∧ fromLife oldGood)
    : ∃ k, recalled k ∧ fromLife k := ⟨oldGood,passage⟩

/-- ST Suppl. 98.7, s. c. 2 The retained intelligible species. -/
theorem retained_intellectual_knowledge_and_possible_exercise_have_distinct_premises
    (Kind : Type)
    (habit : Kind)
    (mental losesSubject destroyed lost usable : Kind → Prop)
    (intellectual : mental habit)
    (bearer : ∀ k, mental k → ¬ losesSubject k)
    (division : ∀ k, lost k → losesSubject k ∨ destroyed k)
    (noContrary : ¬ destroyed habit)
    (useRule : ∀ k, ¬ lost k → usable k)
    : ¬ lost habit ∧ usable habit := by
  have stays := Aquinas.Prima.the_intellectual_component_of_science_survives_separation _ _ _ _ _ _ intellectual bearer division noContrary
  exact ⟨stays,useRule _ stays⟩

/-- ST Suppl. 98.7, co. Two sources of the affect accompanying knowledge. -/
theorem retained_knowledge_may_cause_grief_through_its_object_or_through_recognition_of_its_imperfection
    (Kind : Type)
    (lostGood ignorance : Kind)
    (considered painfulObject perceivedDefect grieves : Kind → Prop)
    (objects : considered lostGood ∧ painfulObject lostGood)
    (act : considered ignorance ∧ perceivedDefect ignorance)
    (routeOne : ∀ k, painfulObject k → grieves k)
    (routeTwo : ∀ k, perceivedDefect k → grieves k)
    : (considered lostGood ∧ grieves lostGood) ∧ (considered ignorance ∧ grieves ignorance) := ⟨⟨objects.1,routeOne _ objects.2⟩,act.1,routeTwo _ act.2⟩

/-- ST Suppl. 98.7, ad 1 The first objection’s suppressed qualification. -/
theorem pleasantness_considered_in_itself_is_compatible_with_grief_from_a_circumstance
    (Kind : Type)
    (memory : Kind)
    (considered pleasurable : Kind → Prop)
    (qualified : considered memory ∧ ¬ pleasurable memory)
    : ¬ (∀ k, considered k → pleasurable k) := fun all => qualified.2 (all _ qualified.1)

/-- ST Suppl. 98.7, ad 2 The specific ground of distraction. -/
theorem a_different_relation_to_the_body_can_leave_contemplation_uninterrupted_despite_suffering
    (Kind : Type)
    (thought : Kind)
    (distressed considers : Kind → Prop)
    (state : distressed thought ∧ considers thought)
    : ¬ (∀ k, distressed k → ¬ considers k) := fun all => all _ state.1 state.2

/-- ST Suppl. 98.7, ad 3 Time as an incidental cause. -/
theorem without_the_relevant_change_duration_alone_fails_as_a_sufficient_cause_of_forgetting
    (after change forgetFromTime : Prop)
    (post : after → ¬ change)
    (pre : ¬ after → ¬ change)
    (alternatives : after ∨ ¬ after)
    (requiresChange : forgetFromTime → change)
    : ¬ forgetFromTime := fun h => alternatives.elim (fun a => post a (requiresChange h)) (fun a => pre a (requiresChange h))

end Aquinas.Supplement
