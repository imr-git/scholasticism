import Scholasticism.Aquinas.MoralSorrowCauses

namespace Aquinas.MoralSorrowEffects

/-- I-II.37.1. Absorption in intense pain can deprive new learning of the concentrated attention it requires. -/
theorem pain_can_prevent_learning_through_attention
    {P : Type}
    (absorbed attendsToLesson learns : P → Prop)
    (p : P)
    (pain : absorbed p)
    (distraction : ∀ x, absorbed x → ¬ attendsToLesson x)
    (inquiry : ∀ x, learns x → attendsToLesson x) :
    ¬ learns p := fun h => distraction p pain (inquiry p h)

/-- I-II.37.2. A burden that eliminates hope of escape can stop the inward movement of seeking a remedy. -/
theorem grief_without_hope_can_suppress_response
    {P : Type}
    (overwhelmed hopes seeksEscape : P → Prop)
    (p : P)
    (grief : overwhelmed p)
    (weight : ∀ x, overwhelmed x → ¬ hopes x)
    (motive : ∀ x, seeksEscape x → hopes x) :
    ¬ seeksEscape p := fun h => weight p grief (motive p h)

/-- I-II.37.3. While an unwelcome task is weakened by sorrow, an action directed to relief can be strengthened if hope remains. -/
theorem sorrow_can_spur_a_remedial_action
    {A : Type}
    (unwelcome aimsAtRelief hopeful weakened strengthened : A → Prop)
    (burden remedy : A)
    (displeasure : unwelcome burden)
    (action : aimsAtRelief remedy)
    (hope : hopeful remedy)
    (resistance : ∀ x, unwelcome x → weakened x)
    (recovery : ∀ x, aimsAtRelief x → hopeful x → strengthened x) :
    weakened burden ∧ strengthened remedy := ⟨resistance burden displeasure, recovery remedy action hope⟩

/-- I-II.37.4. On Aquinas’s physiological premises sorrow contracts appetite and obstructs the bodily movement sustaining life. -/
theorem sorrow_and_vital_motion_in_aquinas_physiology
    {A : Type}
    (sorrow contracts obstructsVital bodilyHarm : A → Prop)
    (a : A)
    (present : sorrow a)
    (retracts : ∀ x, sorrow x → contracts x)
    (correspondence : ∀ x, contracts x → obstructsVital x)
    (harm : ∀ x, obstructsVital x → bodilyHarm x) :
    bodilyHarm a := harm a (correspondence a (retracts a present))

end Aquinas.MoralSorrowEffects
