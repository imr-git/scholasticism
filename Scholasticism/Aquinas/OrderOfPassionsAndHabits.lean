import Scholasticism.Aquinas.MoralDelightValue
import Scholasticism.Aquinas.MoralHabitSubjects

namespace Aquinas.OrderOfPassionsAndHabits

/-- I-II.34 pr. The second question is conditional on a negative answer
    to the first. A good delight removes one universal; an apparently
    fitting but unsuitable object separately removes the other. -/
theorem excluding_two_universal_verdicts_about_delight_takes_two_witnesses {A G : Type}
    (rests : A → G → Prop) (fitting apparent : G → Prop) (good evil : A → Prop)
    (virtuous illusory : A) (right misleading : G)
    (first : rests virtuous right) (ordered : fitting right)
    (value : ∀ x g, rests x g → fitting g → good x)
    (seems : apparent misleading) (unfit : ¬ fitting misleading) (second : rests illusory misleading)
    (necessary : ∀ x g, good x → rests x g → fitting g) (opposed : ∀ x, good x → ¬ evil x) :
    (¬ ∀ x, evil x) ∧ (¬ ∀ x, good x) := by
  obtain ⟨x, gx⟩ := Aquinas.MoralDelightValue.good_delight_in_a_virtuous_operation
    rests fitting good virtuous right first ordered value
  have bad := (Aquinas.MoralDelightValue.apparent_good_does_not_ensure_unqualified_goodness
    rests apparent fitting good illusory misleading seems unfit second necessary).2
  exact ⟨fun all => opposed x gx (all x), fun all => bad (all illusory)⟩

/-- I-II.49 pr. The Prima has treated powers. Among intrinsic
    principles of action, whatever still needs treatment must be a habit.
    A habit under study can perfect a power whose treatment is complete. -/
theorem treating_the_powers_leaves_habits_as_the_remaining_intrinsic_principles {E : Type}
    (intrinsic faculty habit treated : E → Prop)
    (division : ∀ e, intrinsic e → faculty e ∨ habit e) (prior : ∀ e, faculty e → treated e) :
    ∀ e, intrinsic e → ¬ treated e → habit e :=
  fun e inside openCase => (division e inside).resolve_left (fun p => openCase (prior e p))

/-- I-II.49 pr. and 50.2. What remains to be explained about an
    operative habit includes a relation to an already considered power. -/
theorem a_new_inquiry_about_a_habit_can_have_an_already_treated_power_as_its_subject {H P : Type}
    (operative : H → Prop) (proximate faculty treated : P → Prop) (inSubject : H → P → Prop)
    (h : H) (operation : operative h) (principle : ∀ x, operative x → ∃ p, proximate p ∧ inSubject x p)
    (powerOfSoul : ∀ p, proximate p → faculty p) (prior : ∀ p, faculty p → treated p) :
    ∃ p, faculty p ∧ inSubject h p ∧ treated p := by
  obtain ⟨p, power, subject⟩ := Aquinas.MoralHabitSubjects.operative_habits_in_powers_of_soul
    operative proximate faculty inSubject h operation principle powerOfSoul
  exact ⟨p, power, subject, prior _ power⟩

end Aquinas.OrderOfPassionsAndHabits
