import Scholasticism.Aquinas.MoralHabitSubjects

namespace Aquinas.MoralHabitCauses

/-- I-II.51.1. A natural aptitude can supply a beginning without already supplying the completed habit. -/
theorem natural_beginning_and_acquired_completion
    {P : Type}
    (naturalAptitude beginning needsExercise complete : P → Prop)
    (p : P)
    (temperament : naturalAptitude p)
    (disposition : ∀ x, naturalAptitude x → beginning x)
    (notYet : needsExercise p)
    (formed : ∀ x, complete x → ¬ needsExercise x) :
    beginning p ∧ ¬ complete p := ⟨disposition p temperament, fun h => formed p h notYet⟩

/-- I-II.51.2. A power moved by reason can itself be disposed through repeated acts of its mover. -/
theorem repeated_acts_dispose_the_recipient
    {P : Type}
    (moved repeated disposed stableHabit : P → Prop)
    (appetite : P)
    (reason : moved appetite)
    (practice : repeated appetite)
    (action : ∀ x, moved x → repeated x → disposed x)
    (quality : ∀ x, disposed x → repeated x → stableHabit x) :
    stableHabit appetite := quality appetite (action appetite reason practice) practice

/-- I-II.51.3. One practical judgment in one circumstance leaves other determinations of appetite unformed. -/
theorem one_act_does_not_form_moral_virtue
    {A : Type}
    (singleParticular settlesAll moralHabit : A → Prop)
    (a : A)
    (single : singleParticular a)
    (remaining : ∀ x, singleParticular x → ¬ settlesAll x)
    (settled : ∀ x, moralHabit x → settlesAll x) :
    ¬ moralHabit a := fun h => remaining a single (settled a h)

/-- I-II.51.4. A disposition proportioned to an end beyond nature must itself exceed the natural capacity of its recipient. -/
theorem supernatural_end_requires_infused_habits
    {H E : Type}
    (disposesTo : H → E → Prop)
    (exceedsEnd : E → Prop)
    (exceedsHabit infused : H → Prop)
    (h : H)
    (blessedness : E)
    (orientation : disposesTo h blessedness)
    (endAbove : exceedsEnd blessedness)
    (proportion : ∀ x e, disposesTo x e → exceedsEnd e → exceedsHabit x)
    (origin : ∀ x, exceedsHabit x → infused x) :
    infused h := origin h (proportion h blessedness orientation endAbove)

end Aquinas.MoralHabitCauses
