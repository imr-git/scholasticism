import Scholasticism.Aquinas.ActionForAnEnd

namespace Aquinas.PriorityAsCauseAndKnowingAnEndAsDirector

/-- I–II.1.1 arg. 1 and ad 1. Grant the objector both that a cause is prior and that the end is last in execution. The conflict depends on substituting priority in execution for priority as a cause. -/
theorem the_temporal_objection_to_final_causation_requires_every_cause_to_precede_its_effect_in_execution
    : ∃ (intended executed : Bool → Nat),
      intended true < intended false ∧ executed false < executed true ∧
      ¬ (∀ e m, intended e < intended m → executed e < executed m) := by
  obtain ⟨intended, executed, prior, later⟩ := Aquinas.ActionForAnEnd.first_in_intention_can_be_last_in_execution
  exact ⟨intended, executed, prior, later, fun transfer => Nat.lt_asymm later (transfer true false prior)⟩

/-- I–II.1.2 arg. 1 and ad 1. An end can be known by the director and sought in the commanded deed without being known by the person following the command. -/
theorem the_recipient_can_follow_a_command_without_knowing_the_end_that_the_director_knows
    {Agent Goal : Type} (director recipient : Agent) (endSought : Goal)
    (orders : Agent → Agent → Goal → Prop) (tends knows : Agent → Goal → Prop)
    (command : orders director recipient endSought)
    (effect : ∀ p q g, orders p q g → tends q g)
    (direction : ∀ p q g, orders p q g → knows p g)
    (unaware : ¬ knows recipient endSought) :
    director ≠ recipient ∧ tends recipient endSought ∧ (∃ p, knows p endSought) ∧
      ¬ (∀ p g, tends p g → knows p g) := by
  have known := direction _ _ _ command
  have directed := Aquinas.ActionForAnEnd.receiving_direction_to_an_end_can_leave_the_directors_end_unknown
    director recipient endSought orders tends knows command effect unaware
  exact ⟨fun same => unaware (same ▸ known), directed.1, ⟨director, known⟩, directed.2⟩

end Aquinas.PriorityAsCauseAndKnowingAnEndAsDirector
