import Scholasticism.Aquinas.TheActiveLife

namespace Aquinas.PrecedenceOfTheTwoLives

/-- II-II.182.1, co.. Aquinas allows an immediate need to give active service the practical preference in that circumstance. -/
theorem priority_in_itself_is_compatible_with_a_different_choice_under_urgent_need
    {A C : Type}
    (betterInItself : A → A → Prop)
    (preferableIn : C → A → A → Prop)
    (contemplation service : A)
    (necessity : C)
    (generalRank : betterInItself contemplation service)
    (urgentDuty : preferableIn necessity service contemplation)
    (asymmetry : ∀ c x y, preferableIn c x y → ¬ preferableIn c y x) :
    betterInItself contemplation service ∧ ¬ (∀ c, preferableIn c contemplation service) := ⟨generalRank, fun h => asymmetry necessity service contemplation urgentDuty (h necessity)⟩

/-- II-II.182.2, co.. Aquinas’s exceptional minister can act from more abundant charity than another contemplative, despite the ordering of the kinds of life. -/
theorem comparison_by_kind_does_not_determine_each_individuals_merit
    {P K : Type}
    (kind : P → K)
    (higherKind : K → K → Prop)
    (greaterCharity greaterMerit : P → P → Prop)
    (minister contemplative : P)
    (ranking : higherKind (kind contemplative) (kind minister))
    (actualLove : greaterCharity minister contemplative)
    (root : ∀ p q, greaterCharity p q → greaterMerit p q) :
    higherKind (kind contemplative) (kind minister) ∧ greaterMerit minister contemplative := ⟨ranking, root minister contemplative actualLove⟩

/-- II-II.182.3, co.. Aquinas distinguishes exclusive attention during a task from the calming effect of moral exercise upon later contemplation. -/
theorem exercise_of_service_can_prepare_later_contemplation_while_occupying_present_attention
    {T : Type}
    (occupied contemplating dispositionsImproved : T → Prop)
    (now later : T)
    (currentTask : occupied now)
    (rivalry : ∀ t, occupied t → ¬ contemplating t)
    (laterEffect : dispositionsImproved later) :
    ¬ contemplating now ∧ dispositionsImproved later := ⟨rivalry now currentTask, laterEffect⟩

/-- II-II.182.4, co. Aquinas gives activity priority as preparation and contemplation priority as direction. Explicit orderings on the same two lives show why there is no cycle in either relation. -/
inductive FormOfLife where
  | active | contemplative
  deriving DecidableEq

def precedesInAcquisition (a b : FormOfLife) : Prop := a = .active ∧ b = .contemplative

def precedesInDirection (a b : FormOfLife) : Prop := a = .contemplative ∧ b = .active

theorem priority_in_acquisition_and_priority_in_direction_can_run_opposite_ways :
    (∀ a, ¬ precedesInAcquisition a a) ∧ (∀ a, ¬ precedesInDirection a a) ∧
    precedesInAcquisition .active .contemplative ∧ precedesInDirection .contemplative .active := by
  refine ⟨?_, ?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · intro a
    cases a <;> simp [precedesInAcquisition]
  · intro a
    cases a <;> simp [precedesInDirection]

end Aquinas.PrecedenceOfTheTwoLives
