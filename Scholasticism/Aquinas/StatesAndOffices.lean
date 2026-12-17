import Scholasticism.Aquinas.PrecedenceOfTheTwoLives

namespace Aquinas.StatesAndOffices

/-- II-II.183.1, co.. A free person can perform a service of the same outward kind as one performed by a servant, while the standing relation differs. -/
theorem an_act_of_service_does_not_by_itself_fix_the_agents_state
    {P : Type}
    (serves free heldInServitude : P → Prop)
    (helper : P)
    (actOfService : serves helper)
    (standing : free helper)
    (exclusion : ∀ p, free p → ¬ heldInServitude p) :
    ¬ (∀ p, serves p → heldInServitude p) := fun h => exclusion helper standing (h helper actOfService)

/-- II-II.183.2, co.. Aquinas uses the body’s differentiated members to explain why the community can discharge tasks that one member does not perform. -/
theorem the_division_of_tasks_can_supply_a_community_with_work_beyond_any_one_member
    {P A : Type}
    (canPerform : P → A → Prop)
    (first second : P)
    (firstTask secondTask : A)
    (firstOffice : canPerform first firstTask)
    (otherOffice : canPerform second secondTask)
    (differentiation : ¬ canPerform first secondTask) :
    (∃ p, canPerform p firstTask) ∧ (∃ p, canPerform p secondTask) ∧ ¬ canPerform first secondTask := ⟨⟨first, firstOffice⟩, ⟨second, otherOffice⟩, differentiation⟩

/-- II-II.183.3, co.. Aquinas distinguishes ecclesial state, assigned work and rank within an order; the last can vary where the office is shared. -/
theorem difference_in_grade_can_persist_within_one_office
    {P O G : Type}
    (office : P → O)
    (grade : P → G)
    (first second : P)
    (sharedTask : office first = office second)
    (distinction : grade first ≠ grade second) :
    ¬ (∀ p q, office p = office q → grade p = grade q) := fun h => distinction (h first second sharedTask)

/-- II-II.183.4, co.. Aquinas distinguishes degrees in the movement from servitude to sin towards freely serving justice. -/
theorem the_beginning_progress_and_completion_of_service_are_distinct_stages
    {P : Type}
    (entered advancing attained : P → Prop)
    (learner : P)
    (begun : entered learner)
    (progress : advancing learner)
    (incomplete : ¬ attained learner) :
    ∃ p, entered p ∧ advancing p ∧ ¬ attained p := ⟨learner, begun, progress, incomplete⟩

end Aquinas.StatesAndOffices
