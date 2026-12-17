import Scholasticism.Aquinas.PatienceAndSorrow

namespace Aquinas.PerseveranceAndDuration

/-- II-II.137.1, co.. Aquinas identifies the difficulty of continuing long enough to complete a good work as a distinct matter of virtue. -/
theorem duration_can_add_a_difficulty_beyond_the_kind_of_act
    {A K : Type}
    (kind : A → K)
    (prolonged : A → Prop)
    (brief extended : A)
    (commonObject : kind brief = kind extended)
    (usual : ¬ prolonged brief)
    (duration : prolonged extended) :
    ¬ (∀ x y, kind x = kind y → (prolonged x ↔ prolonged y)) := fun h => usual ((h brief extended commonObject).2 duration)

/-- II-II.137.2, co.. Fortitude concerns the gravest danger, while perseverance concerns the difficulty of maintaining the same work over time. -/
theorem perseverance_is_allied_to_fortitude_by_steadiness_under_difficulty
    {V : Type}
    (maintainsFirmnessInDifficulty handlesDuration secondaryToCourage : V → Prop)
    (perseverance : V)
    (steadfast : maintainsFirmnessInDifficulty perseverance)
    (time : handlesDuration perseverance)
    (comparison : ∀ v, maintainsFirmnessInDifficulty v → handlesDuration v → secondaryToCourage v) :
    secondaryToCourage perseverance := comparison perseverance steadfast time

/-- II-II.137.3, co.. Duration itself can be an obstacle even when no distinct exterior opposition is present. -/
theorem constancy_and_perseverance_can_differ_in_the_source_of_the_hindrance
    {A : Type}
    (difficultByDuration externallyOpposed : A → Prop)
    (work : A)
    (length : difficultByDuration work)
    (quiet : ¬ externallyOpposed work) :
    ¬ (∀ a, difficultByDuration a → externallyOpposed a) := fun h => quiet (h work length)

/-- II-II.137.4, co.. Aquinas distinguishes habitual grace and a present choice from the further divine help he holds necessary for remaining in good to the end. -/
theorem choosing_to_continue_does_not_secure_the_whole_future_execution
    {P : Type}
    (choosesToContinue securedByChoiceAlone canStillTurn : P → Prop)
    (person : P)
    (choice : choosesToContinue person)
    (mutableWill : canStillTurn person)
    (settled : ∀ p, securedByChoiceAlone p → ¬ canStillTurn p) :
    ∃ p, choosesToContinue p ∧ ¬ securedByChoiceAlone p := ⟨person, choice, fun h => settled person h mutableWill⟩

end Aquinas.PerseveranceAndDuration
