import Scholasticism.Aquinas.SupplementDifferencesOfCondition

namespace Aquinas.Supplement

/-- ST Suppl. 69.7. Is one place needed for each of two opposed ends? (objection 1). -/
theorem one_kind_of_final_bliss_does_not_imply_that_every_departure_from_it_has_the_same_form
    (E : Type)
    (faultOne faultTwo : E)
    (failsToReach : E → Prop)
    (kind : E → Nat)
    (twoFailures : failsToReach faultOne ∧ failsToReach faultTwo)
    (differ : kind faultOne ≠ kind faultTwo)
    : ¬ (∀ x y, failsToReach x → failsToReach y → kind x = kind y) := fun h => differ (h faultOne faultTwo twoFailures.1 twoFailures.2)

/-- ST Suppl. 69.7. Place of action and place of recompense (objection 2). -/
theorem a_common_site_of_meriting_does_not_force_a_common_outcome_of_the_different_acts_performed_there
    (E : Type)
    (one other : E)
    (siteOfAction destination : E → Nat)
    (oneSite : siteOfAction one = siteOfAction other)
    (divergent : destination one ≠ destination other)
    : ¬ (∀ x y, siteOfAction x = siteOfAction y → destination x = destination y) := fun h => divergent (h one other oneSite)

/-- ST Suppl. 69.7. Counting faults and counting penal states (objection 3). -/
theorem three_general_fault_names_do_not_bound_the_number_of_states_if_a_single_name_admits_several_respects
    (E : Type)
    (naturalOnly personalAlso : E)
    (faultClass destination : E → Nat)
    (sameClass : faultClass naturalOnly = faultClass personalAlso)
    (difference : destination naturalOnly ≠ destination personalAlso)
    : ¬ (∀ x y, faultClass x = faultClass y → destination x = destination y) := fun h => difference (h naturalOnly personalAlso sameClass)

/-- ST Suppl. 69.7. The dark air in 2 Peter 2 (contrary argument 1). -/
theorem the_dark_air_would_enlarge_the_inventory_only_if_a_site_of_angelic_office_were_a_site_of_final_recompense
    (E : Type)
    (air : E)
    (assignedForOffice recompenseSite : E → Prop)
    (office : assignedForOffice air ∧ ¬ recompenseSite air)
    : ¬ (∀ p, assignedForOffice p → recompenseSite p) := fun h => office.2 (h air office.1)

/-- ST Suppl. 69.7. Enoch, Elijah and the earthly paradise (contrary argument 2). -/
theorem the_earthly_paradise_would_supply_an_additional_receptacle_only_if_translation_ended_the_state_of_wayfaring
    (E : Type)
    (enoch elias : E)
    (translated wayfarer : E → Prop)
    (casesGiven : (translated enoch ∧ wayfarer enoch) ∧ (translated elias ∧ wayfarer elias))
    : ¬ (∀ p, translated p → ¬ wayfarer p) ∧ wayfarer elias := ⟨fun h => h enoch casesGiven.1.1 casesGiven.1.2, casesGiven.2.2⟩

/-- ST Suppl. 69.7. A hypothetical person with original and only venial sin (contrary argument 3). -/
theorem if_an_admissible_case_were_in_none_of_the_five_classes_the_fivefold_scheme_would_not_be_exhaustive
    (E : Type)
    (caseAtDeath : E)
    (admissible heaven hell fathers children purgation : E → Prop)
    (hypothetical : admissible caseAtDeath)
    (exclusions : ¬ heaven caseAtDeath ∧ ¬ hell caseAtDeath ∧ ¬ fathers caseAtDeath ∧ ¬ children caseAtDeath ∧ ¬ purgation caseAtDeath)
    : ¬ (∀ x, admissible x → heaven x ∨ hell x ∨ fathers x ∨ children x ∨ purgation x) := fun h => (h caseAtDeath hypothetical).elim exclusions.1 (fun h₂ => h₂.elim exclusions.2.1 (fun h₃ => h₃.elim exclusions.2.2.1 (fun h₄ => h₄.elim exclusions.2.2.2.1 exclusions.2.2.2.2)))

/-- ST Suppl. 69.7. Infinitely many degrees (contrary argument 4). -/
theorem diversity_in_degree_does_not_yield_diversity_of_receptacle_unless_the_assignment_distinguishes_every_degree
    (E : Type)
    (one other : E)
    (degree site : E → Nat)
    (differentDegrees : degree one ≠ degree other)
    (sharedSite : site one = site other)
    : ¬ (∀ x y, degree x ≠ degree y → site x ≠ site y) := fun h => h one other differentDegrees sharedSite

/-- ST Suppl. 69.7. Earthly places and the narratives of Gregory (contrary argument 5). -/
theorem a_place_of_exceptional_punishment_need_not_be_its_assigned_receptacle
    (E : Type)
    (earthlySite : E)
    (occasionalPenalty designatedReceptacle : E → Prop)
    (gregorianExample : occasionalPenalty earthlySite ∧ ¬ designatedReceptacle earthlySite)
    : ¬ (∀ p, occasionalPenalty p → designatedReceptacle p) := fun h => gregorianExample.2 (h earthlySite gregorianExample.1)

/-- ST Suppl. 69.7. An intermediate reward symmetrical to purgation (contrary argument 6). -/
theorem mixed_moral_histories_do_not_force_two_symmetric_intermediate_states_unless_the_terminal_goods_are_symmetric
    (E : Type)
    (blessed penalized : E)
    (excludesEveryOpposite : E → Prop)
    (asymmetry : excludesEveryOpposite blessed ∧ ¬ excludesEveryOpposite penalized)
    : blessed ≠ penalized := fun h => asymmetry.2 (h ▸ asymmetry.1)

/-- ST Suppl. 69.7. Two periods of waiting (contrary argument 7). -/
theorem lack_of_bodily_glory_and_lack_of_spiritual_glory_distinguish_different_conditions_only_if_they_affect_the_same_essential_reward
    (E : Type)
    (beforeChrist afterChrist : E)
    (hasEssentialReward hasBodilyGlory : E → Prop)
    (later : hasEssentialReward afterChrist ∧ ¬ hasBodilyGlory afterChrist)
    (prior : ¬ hasEssentialReward beforeChrist)
    : ¬ (∀ p, ¬ hasBodilyGlory p → ¬ hasEssentialReward p) ∧ beforeChrist ≠ afterChrist := ⟨fun h => h afterChrist later.2 later.1, fun e => prior (e ▸ later.1)⟩

inductive ReasonForPostmortemState where
  | finalGood | penaltyForActualFault | penaltyForOriginalFault
  | delayFromPersonalImpediment | delayFromCommonNature
inductive ReceptacleInSupplement where | paradise | hell | childrensLimbus | purgatory | fathersLimbus
def assignedReceptacle : ReasonForPostmortemState → ReceptacleInSupplement
  | .finalGood => .paradise
  | .penaltyForActualFault => .hell
  | .penaltyForOriginalFault => .childrensLimbus
  | .delayFromPersonalImpediment => .purgatory
  | .delayFromCommonNature => .fathersLimbus
def reasonForAssignment : ReceptacleInSupplement → ReasonForPostmortemState
  | .paradise => .finalGood
  | .hell => .penaltyForActualFault
  | .childrensLimbus => .penaltyForOriginalFault
  | .purgatory => .delayFromPersonalImpediment
  | .fathersLimbus => .delayFromCommonNature
theorem the_five_named_receptacles_are_exhausted_without_identifying_final_good_final_penalties_and_the_two_delays :
    (∀ state, reasonForAssignment (assignedReceptacle state) = state) ∧
    (∀ place, assignedReceptacle (reasonForAssignment place) = place) := by
  constructor
  · intro state
    cases state <;> rfl
  · intro place
    cases place <;> rfl

/-- ST Suppl. 69.7. Dionysius and Aristotle on the many ways to miss a good (reply 1). -/
theorem one_positive_end_is_consistent_with_multiple_distinct_ways_of_missing_it
    (E : Type)
    (one other good : E)
    (misses : E → E → Prop)
    (different : one ≠ other)
    (commonEnd : misses one good ∧ misses other good)
    : ∃ x y, x ≠ y ∧ misses x good ∧ misses y good := ⟨one, other, different, commonEnd⟩

/-- ST Suppl. 69.7. A shared state of agency (reply 2). -/
theorem a_shared_ability_to_merit_and_demerit_coexists_with_distinct_subsequent_outcomes
    (E : Type)
    (one other : E)
    (canMerit canDemerit : E → Prop)
    (outcome : E → Nat)
    (shared : (canMerit one ∧ canDemerit one) ∧ (canMerit other ∧ canDemerit other))
    (diverge : outcome one ≠ outcome other)
    : ∃ x y, (canMerit x ∧ canDemerit x) ∧ (canMerit y ∧ canDemerit y) ∧ outcome x ≠ outcome y := ⟨one, other, shared.1, shared.2, diverge⟩

/-- ST Suppl. 69.7. Reply to the first contrary (reply 4). -/
theorem assignment_to_an_office_and_assignment_to_recompense_can_have_different_objects_for_the_same_spirit
    (E : Type)
    (demon air fire : E)
    (officeSite finalSite : E → E → Prop)
    (office : officeSite demon air ∧ ¬ finalSite demon air)
    (matthew : finalSite demon fire)
    : air ≠ fire ∧ officeSite demon air := ⟨fun h => office.2 (h ▸ matthew), office.1⟩

/-- ST Suppl. 69.7. Reply to the second contrary (reply 5). -/
theorem the_terrestrial_paradise_falls_outside_the_postmortem_inventory_by_its_wayfarer_condition
    (E : Type)
    (terrestrial : E)
    (wayfarerPlace placeOfRecompense : E → Prop)
    (former : wayfarerPlace terrestrial)
    (criterion : ∀ p, wayfarerPlace p → ¬ placeOfRecompense p)
    : ¬ placeOfRecompense terrestrial := criterion terrestrial former

/-- ST Suppl. 69.7. Reply to the third contrary (reply 6). -/
theorem the_ordinary_temporary_penalty_for_venial_sin_depends_on_associated_grace_in_the_sources_counterfactual
    (E : Type)
    (hypothesized : E)
    (hasGrace purgativeTemporaryPenalty : E → Prop)
    (condition : ∀ s, purgativeTemporaryPenalty s → hasGrace s)
    (hypothetical : ¬ hasGrace hypothesized)
    : ¬ purgativeTemporaryPenalty hypothesized := fun h => hypothetical (condition hypothesized h)

/-- ST Suppl. 69.7. Reply to the fourth contrary (reply 7). -/
theorem equal_state_with_distinct_degrees_preserves_the_receptacle_when_the_assignment_factors_through_state
    (E : Type)
    (first second : E)
    (state degree : E → Nat)
    (assigned : Nat → Nat)
    (common : state first = state second)
    (difference : degree first ≠ degree second)
    : assigned (state first) = assigned (state second) ∧ degree first ≠ degree second := ⟨congrArg assigned common, difference⟩

/-- ST Suppl. 69.7. Reply to the fifth contrary (reply 8). -/
theorem an_earthly_site_of_exceptional_instruction_and_a_punishment_during_wayfaring_both_fall_outside_the_inventory_for_different_reasons
    (E : Type)
    (unusual duringLife : E)
    (ordinarilyDesignated afterDeath : E → Prop)
    (casesGiven : (¬ ordinarilyDesignated unusual ∧ afterDeath unusual) ∧ (ordinarilyDesignated duringLife → ¬ afterDeath duringLife))
    : ¬ (ordinarilyDesignated unusual ∧ afterDeath unusual) ∧ ¬ (ordinarilyDesignated duringLife ∧ afterDeath duringLife) := ⟨fun h => casesGiven.1.1 h.1, fun h => casesGiven.2 h.1 h.2⟩

/-- ST Suppl. 69.7. Reply to the sixth contrary (reply 9). -/
theorem mitigation_due_to_a_past_good_can_lower_a_penalty_without_eliminating_the_penal_state
    (withoutMitigation withMitigation : Nat)
    (stillPositive : 0 < withMitigation)
    (mitigation : withMitigation < withoutMitigation)
    : 0 < withoutMitigation ∧ withMitigation ≠ withoutMitigation := ⟨Nat.lt_trans stillPositive mitigation, Nat.ne_of_lt mitigation⟩

/-- ST Suppl. 69.7. Reply to the seventh contrary (reply 10). -/
theorem if_the_essential_reward_is_preserved_a_change_in_bodily_glory_does_not_change_the_assigned_site
    (E : Type)
    (before after : E)
    (essential : E → Nat)
    (place : Nat → Nat)
    (embodiedGlory : E → Prop)
    (sameEssential : essential before = essential after)
    (newlyBodily : ¬ embodiedGlory before ∧ embodiedGlory after)
    : place (essential before) = place (essential after) ∧ before ≠ after := ⟨congrArg place sameEssential, fun h => newlyBodily.1 (h ▸ newlyBodily.2)⟩

end Aquinas.Supplement
