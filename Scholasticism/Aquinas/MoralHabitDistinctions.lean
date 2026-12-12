import Scholasticism.Aquinas.MoralHabitLoss

namespace Aquinas.MoralHabitDistinctions

/-- I-II.54.1. A single receptive faculty may have distinct habits ordered to specifically different acts. -/
theorem many_habits_in_one_power
    {H P A : Type}
    (subject : H → P)
    (operation : H → A)
    (h k : H)
    (power : P)
    (first : subject h = power)
    (second : subject k = power)
    (acts : operation h ≠ operation k) :
    subject h = subject k ∧ h ≠ k := ⟨first.trans second.symm, fun eq => acts (congrArg operation eq)⟩

/-- I-II.54.2. For habits defined by relation to a formal object, a difference of object can distinguish their species. -/
theorem formal_object_distinguishes_habits
    {H S G : Type}
    (species : H → S)
    (characteristic : S → G)
    (object : H → G)
    (h k : H)
    (form : ∀ x, object x = characteristic (species x))
    (distinction : object h ≠ object k) :
    species h ≠ species k := fun eq => distinction ((form h).trans ((congrArg characteristic eq).trans (form k).symm))

/-- I-II.54.3. Virtuous and vicious habits orient action differently with respect to human rational nature. -/
theorem virtue_and_vice_diverge_in_species
    {H S : Type}
    (species : H → S)
    (rationallyFitting : S → Prop)
    (virtue vice : H)
    (good : rationallyFitting (species virtue))
    (evil : ¬ rationallyFitting (species vice)) :
    species virtue ≠ species vice := fun eq => evil (eq ▸ good)

/-- I-II.54.4. What unifies many applications of one habit is a common formal aspect. -/
theorem unity_of_a_habit_despite_many_applications
    {A G : Type}
    (exercised : A → Prop)
    (aspect : A → G)
    (oneAspect : G)
    (x y : A)
    (scope : ∀ a, exercised a → aspect a = oneAspect)
    (first : exercised x)
    (second : exercised y)
    (distinct : x ≠ y) :
    x ≠ y ∧ aspect x = aspect y := ⟨distinct, (scope x first).trans (scope y second).symm⟩

end Aquinas.MoralHabitDistinctions
