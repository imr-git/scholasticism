import Scholasticism.Aquinas.MoralHabit

namespace Aquinas.MoralHabitSubjects

/-- I-II.50.1. Natural bodily action is fixed while voluntary bodily action is performed as the instrument of the soul. -/
theorem body_not_principal_subject_of_an_operative_habit
    {A : Type}
    (natural instrumental principalBodilyHabit : A → Prop)
    (a : A)
    (division : natural a ∨ instrumental a)
    (fixed : ∀ x, natural x → ¬ principalBodilyHabit x)
    (tool : ∀ x, instrumental x → ¬ principalBodilyHabit x) :
    ¬ principalBodilyHabit a := division.elim (fixed a) (tool a)

/-- I-II.50.2. Operative dispositions perfect the proximate principles of action, which for the soul are its powers. -/
theorem operative_habits_in_powers_of_soul
    {H P : Type}
    (operative : H → Prop)
    (proximate powerOfSoul : P → Prop)
    (inSubject : H → P → Prop)
    (h : H)
    (operation : operative h)
    (principle : ∀ x, operative x → ∃ p, proximate p ∧ inSubject x p)
    (faculty : ∀ p, proximate p → powerOfSoul p) :
    ∃ p, powerOfSoul p ∧ inSubject h p := by
  obtain ⟨p, near, subject⟩ := principle h operation
  exact ⟨p, faculty p near, subject⟩

/-- I-II.50.3. The earlier fixed-determination result applies to sensitive operation considered under natural instinct alone. -/
theorem instinct_fixed_to_one_excludes_operative_habit
    {P A : Type}
    (available : P → A → Prop)
    (admitsHabit instinct : P → Prop)
    (p : P)
    (needsAlternatives : ∀ s, admitsHabit s → ∃ a b, available s a ∧ available s b ∧ a ≠ b)
    (fixed : ∀ s a b, instinct s → available s a → available s b → a = b)
    (nature : instinct p) :
    ¬ admitsHabit p := Aquinas.MoralHabit.unique_determination_excludes_habitual_disposition available admitsHabit p needsAlternatives (fun a b => fixed p a b nature)

/-- I-II.50.4. The subject of the habit of contemplation is the power whose proper act contemplation is. -/
theorem scientific_habit_in_the_intellect
    {P H A : Type}
    (facultyOf : A → P)
    (subjectOf : H → P)
    (enables : H → A → Prop)
    (intellect : P)
    (knowledge : H)
    (considering : A)
    (properAct : facultyOf considering = intellect)
    (science : enables knowledge considering)
    (perfection : ∀ h a, enables h a → subjectOf h = facultyOf a) :
    subjectOf knowledge = intellect := (perfection knowledge considering science).trans properAct

/-- I-II.50.5. The rational will can be directed toward alternatives, so a stable right orientation calls for a habit. -/
theorem rational_will_needs_operative_disposition
    {P : Type}
    (rational multiple requiresDisposition : P → Prop)
    (will : P)
    (reason : rational will)
    (choice : ∀ x, rational x → multiple x)
    (order : ∀ x, multiple x → requiresDisposition x) :
    requiresDisposition will := order will (choice will reason)

/-- I-II.50.6. Only God is pure actuality. An immaterial angel remains in potency to a perfection beyond its proper nature. -/
theorem angelic_immateriality_does_not_imply_pure_act
    {P : Type}
    (immaterial pureAct beyondNature canReceive : P → Prop)
    (angel god : P)
    (spirit : immaterial angel)
    (unique : ∀ x, pureAct x → x = god)
    (creature : angel ≠ god)
    (elevated : beyondNature angel)
    (potency : ∀ x, ¬ pureAct x → beyondNature x → canReceive x) :
    immaterial angel ∧ canReceive angel := ⟨spirit, potency angel (fun h => creature (unique angel h)) elevated⟩

end Aquinas.MoralHabitSubjects
