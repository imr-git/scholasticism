import Scholasticism.Aquinas.VaingloryAndManifestation

namespace Aquinas.FaintheartednessAndCapacity

/-- II-II.133.1, co.. Aquinas invokes the unused talent as a case where fear blocks the operation suited to a received ability. -/
theorem refusing_a_fitting_work_can_fall_short_of_ones_capacity
    {A : Type}
    (suitedToCapacity fearfullyAbandoned realizesDueWork : A → Prop)
    (task : A)
    (ability : suitedToCapacity task)
    (omission : fearfullyAbandoned task)
    (failure : ∀ a, fearfullyAbandoned a → ¬ realizesDueWork a) :
    ∃ a, suitedToCapacity a ∧ ¬ realizesDueWork a := ⟨task, ability, failure task omission⟩

/-- II-II.133.2, co.. Aquinas distinguishes the direct opposition of smallness of soul from its causes in judgment or fear. -/
theorem withdrawal_from_a_deserved_great_act_opposes_magnanimity_by_object
    {A : Type}
    (withdrawsFromDueGreatWork willingForDueGreatWork magnanimous : A → Prop)
    (response : A)
    (recoil : withdrawsFromDueGreatWork response)
    (opposition : ∀ a, withdrawsFromDueGreatWork a → ¬ willingForDueGreatWork a)
    (matter : ∀ a, magnanimous a → willingForDueGreatWork a) :
    ¬ magnanimous response := fun h => opposition response recoil (matter response h)

end Aquinas.FaintheartednessAndCapacity
