import Scholasticism.Aquinas.TheStainOfAnActAndTheObjectOfLove

namespace Aquinas.TheObstacleTheDepartureAndTheReturn

/-- I-II.86.2, arg. 1. The inference is valid on the objection’s unrestricted major premise. The reply qualifies the premise by restricting it to positive effects. -/
theorem excluding_habits_and_dispositions_excludes_every_surviving_effect_only_under_an_exhaustive_classification_of_what_can_remain
    {E : Type}
    (stain : E)
    (remains habit disposition : E → Prop)
    (division : ∀ e, remains e → habit e ∨ disposition e)
    (privative : ¬ habit stain ∧ ¬ disposition stain) :
    ¬ remains stain := fun survives => (division _ survives).elim privative.1 privative.2

/-- I-II.86.2, ad 1. A privation can remain even if it supplies no new positive property. The original universal must therefore retain its restriction to positive effects. -/
theorem the_exhaustion_of_positive_remainders_by_habit_and_disposition_is_compatible_with_a_remaining_privation_of_union
    {E : Type}
    (privation : E)
    (remains positive habit disposition : E → Prop)
    (division : ∀ e, remains e → positive e → habit e ∨ disposition e)
    (loss : remains privation)
    (privative : ¬ habit privation ∧ ¬ disposition privation) :
    (remains privation ∧ ¬ positive privation) ∧ ¬ (∀ e, remains e → habit e ∨ disposition e) := by
  have no : ¬ (habit privation ∨ disposition privation) := fun h => h.elim privative.1 privative.2
  exact ⟨⟨loss,fun h => no (division _ loss h)⟩,fun all => no (all _ loss)⟩

/-- I-II.86.2, arg. 2. The objector treats an act as an externally interposed body. That analogy requires the bearer to have retained the same underlying position relative to the light. -/
theorem the_shadow_analogy_would_eliminate_the_stain_if_cessation_preserved_all_other_relations_to_the_source_of_light
    {T : Type}
    (later : T)
    (obstacle shadow unchanged : T → Prop)
    (passed : ¬ obstacle later)
    (geometry : unchanged later)
    (dependence : ∀ t, unchanged t → shadow t → obstacle t) :
    ¬ shadow later := fun h => passed (dependence _ geometry h)

/-- I-II.86.2, ad 2. A transparent medium stays suitably related to the illuminant. The agent who has turned away has changed this relation. Mere removal has different effects in the two cases. -/
theorem removing_an_obstacle_from_a_fixed_medium_and_ceasing_an_act_after_departure_leave_different_conditions_for_illumination
    {C : Type}
    (medium agent : C)
    (blocked aligned lit : C → Prop)
    (clear : ¬ blocked medium ∧ ¬ blocked agent)
    (positions : aligned medium ∧ ¬ aligned agent)
    (illuminated : ∀ c, aligned c → ¬ blocked c → lit c)
    (requiresRelation : ∀ c, lit c → aligned c) :
    (lit medium ∧ ¬ lit agent) ∧ ¬ (∀ c, ¬ blocked c → lit c) := by
  have dark : ¬ lit agent := fun h => positions.2 (requiresRelation _ h)
  exact ⟨⟨illuminated _ positions.1 clear.1,dark⟩,fun all => dark (all _ clear.2)⟩

/-- I-II.86.2, arg. 3. The objection’s efficient-cause maxim supports the inference only if it supplies concurrent dependence. The next reply distinguishes lasting distance. -/
theorem dependence_on_an_earlier_act_implies_simultaneous_cessation_only_if_the_effect_needs_the_act_to_be_current
    {T : Type}
    (later : T)
    (moving distant : T → Prop)
    (ceased : ¬ moving later)
    (concurrency : ∀ t, distant t → moving t) :
    ¬ distant later := fun d => ceased (concurrency _ d)

/-- I-II.86.2, ad 3. The change produces a distance. The persisting distance explains the current defect, allowing the initiating act to cease. The Leonine apparatus also records an affection reading for the initiating term. -/
theorem a_journey_that_has_ended_can_have_produced_the_distance_that_still_explains_the_absence_of_light
    {T : Type}
    (departure rest : T)
    (moved separated lack : T → Prop)
    (start : moved departure)
    (attained : ∀ t, moved t → separated rest)
    (ceased : ¬ moved rest)
    (consequence : ∀ t, separated t → lack t) :
    (separated rest ∧ lack rest ∧ ¬ moved rest) ∧ ¬ (∀ t, lack t → moved t) := by
  have d := attained _ start
  have l := consequence _ d
  exact ⟨⟨d,l,ceased⟩,fun all => ceased (all _ l)⟩

/-- I-II.86.2, s. c.. Joshua 22 distinguishes the continuing consequence attributed to Peor from the accusation about the new altar. The latter is withdrawn when the builders explain the intended witness. -/
theorem the_delegations_appeal_to_a_lasting_peor_stain_can_survive_their_acceptance_that_the_new_altar_is_a_witness
    {E : Type}
    (Peor altar : E)
    (earlierFault continuing erectedForWitness rivalSacrifice : E → Prop)
    (memory : earlierFault Peor ∧ continuing Peor)
    (report : erectedForWitness altar)
    (accepted : ∀ e, erectedForWitness e → ¬ rivalSacrifice e) :
    (earlierFault Peor ∧ continuing Peor ∧ ¬ rivalSacrifice altar) ∧ ¬ (∀ e, continuing e → rivalSacrifice altar) := by
  have n := accepted _ report
  exact ⟨⟨memory.1,memory.2,n⟩,fun all => n (all _ memory.2)⟩

/-- I-II.86.2, co.. The finite transitions encode departure, cessation, and a contrary movement. The application adds the privation associated with separation and the clearing of stain on the return made through grace. -/
theorem the_orientation_left_by_cessation_preserves_the_stain_until_a_return_to_the_light_restores_the_prior_relation
    (stained : Aquinas.MoralStain.Orientation → Prop)
    (privation : stained Aquinas.MoralStain.Orientation.away)
    (restoration : ¬ stained Aquinas.MoralStain.Orientation.toward) :
    stained (Aquinas.MoralStain.afterChange (Aquinas.MoralStain.afterChange .toward .depart) .cease) ∧ ¬ stained (Aquinas.MoralStain.afterChange (Aquinas.MoralStain.afterChange .toward .depart) .returnToGood) := by
  obtain ⟨stops,returns⟩ := Aquinas.MoralStain.cessation_and_return_differ
  rw [stops,returns]
  exact ⟨privation,restoration⟩

end Aquinas.TheObstacleTheDepartureAndTheReturn
