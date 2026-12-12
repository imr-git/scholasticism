import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM XLIV.1 §§2–11, 13–15. Practice can make a later performance easier even though the agent already
    had the basic ability. Suárez takes this improvement as evidence of a persisting disposition in the
    capacity that produced the acts. The capacity must also be able to receive the acquired disposition. -/
theorem dm_44_1_stable_facilitation {Disposition : Type u} {Faculty : Type v}
    (receptive bearsAcquiredOperativeDisposition producesInternalActs participatesInRationalActivity
        belongsToRationalAgent : Faculty → Prop)
    (practiceLeaves facilitates stableDispositionForAction presupposesCapacity : Disposition → Faculty → Prop)
    (h : Disposition)
    (f : Faculty)
    (practice_and_facility : practiceLeaves h f ∧ facilitates h f → stableDispositionForAction h f)
    (underlying_capacity : stableDispositionForAction h f → presupposesCapacity h f ∧ receptive f)
    (acquired_ease : practiceLeaves h f ∧ facilitates h f)
    (rational_exercise : bearsAcquiredOperativeDisposition f → producesInternalActs f ∧
        participatesInRationalActivity f)
    (rational_subject : producesInternalActs f ∧ participatesInRationalActivity f → belongsToRationalAgent f)
    : (stableDispositionForAction h f ∧ presupposesCapacity h f ∧ receptive f) ∧
        (bearsAcquiredOperativeDisposition f → belongsToRationalAgent f) := by
  classical
  aesop

/-- DM XLIV.2 §§3–5. Practice can improve the way a limb executes a movement. On Suárez’s account the
    acquired disposition in the strict sense belongs to the capacity that directs performance. The
    bodily capacity that executes an already determinate command plays a different role. -/
theorem dm_44_2_motor_instrument {Capacity : Type u}
    (solelyExecutesCommands determinedByCommand selectsMannerOfPerformance bearsAcquiredMotorDisposition :
        Capacity → Prop)
    (f : Capacity)
    (execution_by_command : solelyExecutesCommands f → determinedByCommand f)
    (fixed_execution : determinedByCommand f → ¬ selectsMannerOfPerformance f)
    (disposition_allows_choice : bearsAcquiredMotorDisposition f → selectsMannerOfPerformance f)
    : solelyExecutesCommands f → ¬ bearsAcquiredMotorDisposition f := by
  classical
  aesop

/-- DM XLIV.3 §§3–7. Suárez explains a trained animal’s response through changes in what it imagines or
    expects. He reserves an acquired habit in the strict sense for a capacity whose exercise admits a
    relevant choice. The behavioral improvement by itself does not decide between those explanations. -/
theorem dm_44_3_animal_training {Capacity : Type u}
    (nonrationalAnimalAppetite determinedByPresentation exerciseIsOpen bearsAcquiredOperativeDisposition :
        Capacity → Prop)
    (f : Capacity)
    (animal_response : nonrationalAnimalAppetite f → determinedByPresentation f)
    (determinate_response : determinedByPresentation f → ¬ exerciseIsOpen f)
    (habit_requires_openness : bearsAcquiredOperativeDisposition f → exerciseIsOpen f)
    : nonrationalAnimalAppetite f → ¬ bearsAcquiredOperativeDisposition f := by
  classical
  aesop

/-- DM XLIV.4 §§3–8. A person can retain the same representation of a proposition and yet become
    differently disposed to assent to it. Suárez concludes that an intellectual habit contributes
    something beyond retaining the representation. It changes readiness to judge on particular grounds. -/
theorem dm_44_4_intellectual_habit {State : Type u}
    (readyForDistinctAssents needsFurtherBasisForAssent hasAcquiredDispositionToJudge : State → Prop)
    (sameRepresentations differentReadiness representationsSuffice : State → State → Prop)
    (before after : State)
    (representation_unchanged : sameRepresentations before after)
    (readiness_changes : differentReadiness before after)
    (sufficiency_test : representationsSuffice before after → (sameRepresentations before after → ¬
        differentReadiness before after))
    (variation_in_assent : readyForDistinctAssents after → needsFurtherBasisForAssent after)
    (acquired_readiness : ¬ representationsSuffice before after ∧ needsFurtherBasisForAssent after →
        hasAcquiredDispositionToJudge after)
    : (¬ representationsSuffice before after) ∧ (readyForDistinctAssents after →
        hasAcquiredDispositionToJudge after) := by
  classical
  aesop

/-- DM XLIV.5 §§2–10. An acquired habit makes it easier for an agent to produce an act. A change
    confined to receiving an act would leave that productive difference unexplained. Given the
    alternatives Suárez considers, the habit contributes causally to performance. -/
theorem dm_44_5_efficient_assistance {Entity : Type u}
    (makesActEasierToProduce assistance passiveOnly contributesToProducing : Entity → Entity → Prop)
    (h a : Entity)
    (facilitates_performance : makesActEasierToProduce h a)
    (kinds_of_assistance : assistance h a → passiveOnly h a ∨ contributesToProducing h a)
    (contribution_to_production : makesActEasierToProduce h a → assistance h a ∧ ¬ passiveOnly h a)
    : contributesToProducing h a := by
  classical
  aesop

/-- DM XLIV.6 §§6–13. The acquired disposition helps the underlying capacity produce the act itself,
    including the degree of intensity the act attains. Ease of performance follows from that
    cooperation. The agent’s basic ability to perform the act still comes from the capacity. -/
theorem dm_44_6_whole_elicited_act {Entity : Type u}
    (habitCooperates helpsProduceAct dependsOnPower onlyChangesEase sufficesForPerformance : Entity → Entity
        → Prop)
    (h a : Entity)
    (joint_production : habitCooperates h a → helpsProduceAct h a ∧ dependsOnPower h a)
    (contribution_to_act : helpsProduceAct h a → ¬ onlyChangesEase h a)
    (underlying_power_needed : dependsOnPower h a → ¬ sufficesForPerformance h a)
    : habitCooperates h a → ¬ onlyChangesEase h a ∧ ¬ sufficesForPerformance h a := by
  classical
  aesop

/-- DM XLIV.7 §§2–5. A disposition directly contributes to acts of the capacity it modifies. Its
    contribution extends to acts resembling, or within the causal range of, those through which it was
    acquired. It can still guide another capacity indirectly by directing what the agent does. -/
theorem dm_44_7_proper_acts_of_a_habit {Entity : Type u}
    (directlyProduces modifiesCapacity actOf resemblesSource withinAcquiredCausalRange : Entity → Entity → Prop)
    (h a f : Entity)
    (same_acting_capacity : directlyProduces h a → modifiesCapacity h f ∧ actOf a f)
    (fits_causal_range : directlyProduces h a → resemblesSource a h ∨ withinAcquiredCausalRange a h)
    (direct_conditions_fail : ¬ modifiesCapacity h f ∨ (¬ resemblesSource a h ∧ ¬ withinAcquiredCausalRange a
        h))
    : ¬ directlyProduces h a := by
  classical
  aesop

/-- DM XLIV.8 §§6–14, 20–21. An act that leaves an acquired disposition in the capacity helps cause that
    disposition. The disposition can then help produce a later act. Separating the two performances
    explains the reciprocal causal claims without making any act a cause of itself. -/
theorem dm_44_8_acts_generate_habits {Entity : Type u}
    (producesInVirtueOfBeingAnOperation actionItselfProducesFurtherAction : Entity → Prop)
    (generates merelyPrepares efficientlyCauses leavesStableDisposition causesAsProducedFeature : Entity →
        Entity → Prop)
    (a h : Entity)
    (two_causal_accounts : generates a h → merelyPrepares a h ∨ efficientlyCauses a h)
    (lasting_effect : leavesStableDisposition a h → ¬ merelyPrepares a h)
    (acquisition_occurs : generates a h ∧ leavesStableDisposition a h)
    (action_as_such : producesInVirtueOfBeingAnOperation a → actionItselfProducesFurtherAction a)
    (no_second_operation : ¬ actionItselfProducesFurtherAction a)
    (quality_of_performance : efficientlyCauses a h ∧ ¬ producesInVirtueOfBeingAnOperation a →
        causesAsProducedFeature a h)
    : (efficientlyCauses a h) ∧ (causesAsProducedFeature a h) := by
  classical
  aesop

/-- DM XLIV.9 §§6–15. One successful performance can initiate a disposition that further performances
    make stable and easy to exercise. Intellectual assent provides a qualification. A single evident
    demonstration can settle what one accepts as long as one retains the relevant representations. -/
theorem dm_44_9_inchoate_habit {Acquisition : Type u}
    (initialAcquiredDisposition settledHabit rooted rootedThroughPractice confersEase
        sameKindAsDevelopedHabit firstEvidentAssent retainsRepresentations settlesJudgment
        settledInWhatItAccepts : Acquisition → Prop)
    (firstEffectiveAct initiates : Acquisition → Acquisition → Prop)
    (a h k : Acquisition)
    (first_acquisition : firstEffectiveAct a h → initiates a h ∧ initialAcquiredDisposition h)
    (stability_condition : settledHabit h → rooted h)
    (stability_not_yet_reached : ¬ rooted h)
    (practice_settles : rootedThroughPractice k ∧ confersEase k → settledHabit k)
    (continuity_of_kind : initiates a h → sameKindAsDevelopedHabit h)
    (evident_assent : firstEvidentAssent k ∧ retainsRepresentations k → settlesJudgment k)
    (determinate_judgment : settlesJudgment k → settledInWhatItAccepts k)
    : ((firstEffectiveAct a h → initialAcquiredDisposition h ∧ ¬ settledHabit h) ∧ ((firstEffectiveAct a h →
        sameKindAsDevelopedHabit h) ∧ (rootedThroughPractice k ∧ confersEase k → settledHabit k))) ∧
        (firstEvidentAssent k ∧ retainsRepresentations k → settledInWhatItAccepts k) := by
  classical
  aesop

/-- DM XLIV.10 §§3, 9–12, 15–18. Suárez considers it probable that repeating equally intense
    performances makes performance at that level easier until the gain is exhausted. Readiness to
    perform at a higher level calls for a correspondingly stronger cause. These are different senses of
    improvement. -/
theorem dm_44_10_two_senses_of_growth {Practice : Type u}
    (equalPractice belowSaturation easierAtSameDegree strongerSource readinessAboveSource : Practice → Prop)
    (p : Practice)
    (learning_at_fixed_level : equalPractice p ∧ belowSaturation p → easierAtSameDegree p)
    (equal_practice : equalPractice p → ¬ strongerSource p)
    (higher_level_needs_stronger_source : readinessAboveSource p → strongerSource p)
    : equalPractice p ∧ belowSaturation p → easierAtSameDegree p ∧ ¬ readinessAboveSource p := by
  classical
  aesop

/-- DM XLIV.11 §§20–29, 51–57, 62–70. One disposition can extend to several objects when exercising it
    involves the same kind of operation. A science can also develop through several coordinated
    dispositions to demonstrate different conclusions. Their organization explains the unity of the
    science. Suárez leaves open the precise criterion for when one simple disposition suffices. -/
theorem dm_44_11_unity_of_science {Discipline : Type u}
    (distinctDemonstrations hasSeveralAcquiredDispositions coordinated unifiedByOrganization
        singleSimpleQuality : Discipline → Prop)
    (science : Discipline)
    (distinct_demonstrations : distinctDemonstrations science → hasSeveralAcquiredDispositions science)
    (organization_of_parts : coordinated science ∧ hasSeveralAcquiredDispositions science →
        unifiedByOrganization science)
    (plurality_of_dispositions : hasSeveralAcquiredDispositions science → ¬ singleSimpleQuality science)
    : distinctDemonstrations science ∧ coordinated science → unifiedByOrganization science ∧ ¬
        singleSimpleQuality science := by
  classical
  aesop

/-- DM XLIV.12 §§2–6, 9–16, 21–23. Disuse can allow obstacles or contrary activities to arise. Such
    factors can weaken an acquired disposition. Difficulty exercising it is also consistent with the
    disposition’s persisting intact, so interrupted performance alone does not establish intrinsic loss. -/
theorem dm_44_12_disuse_and_loss {Disposition : Type u}
    (dispositionWeakens opposingCause disuseAlone blockedExercise : Disposition → Prop)
    (h : Disposition)
    (loss_needs_cause : dispositionWeakens h → opposingCause h)
    (disuse_without_opposition : disuseAlone h → ¬ opposingCause h)
    (exercise_impeded : blockedExercise h ∧ disuseAlone h)
    : blockedExercise h ∧ ¬ dispositionWeakens h := by
  classical
  aesop

/-- DM XLIV.13 §§37–45, 47–54. An intellectual disposition is theoretical insofar as its aim is
    understanding truth for its own sake. It is practical insofar as it supplies a rule for action.
    Suárez holds that faith can serve both ends under different descriptions. -/
theorem dm_44_13_ends_of_intellectual_habits {Disposition : Type u}
    (aimsAtTruthForItself theoretical givesRuleForAction actionGuiding : Disposition → Prop)
    (h : Disposition)
    (theoretical_end : aimsAtTruthForItself h → theoretical h)
    (practical_end : givesRuleForAction h → actionGuiding h)
    (both_ends : aimsAtTruthForItself h ∧ givesRuleForAction h)
    : actionGuiding h ∧ theoretical h := by
  classical
  aesop

end Suarez.Accidents
