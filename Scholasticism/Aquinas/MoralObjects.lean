import Scholasticism.Aquinas.MoralCircumstances

namespace Aquinas.MoralObjects

/-- I-II.8.1. Rational appetite follows apprehended suitability even where the object lacks real goodness. -/
theorem apparent_good_as_object
    {P G : Type}
    (wills appearsSuitable appearsGood : P → G → Prop)
    (reallyGood : G → Prop)
    (p : P)
    (g : G)
    (rationalAppetite : ∀ x y, wills x y → appearsSuitable x y)
    (apprehension : ∀ x y, appearsSuitable x y → appearsGood x y)
    (chosen : wills p g)
    (mistaken : ¬ reallyGood g) :
    appearsGood p g ∧ ¬ reallyGood g := ⟨apprehension p g (rationalAppetite p g chosen), mistaken⟩

/-- I-II.8.2. Both intrinsically good ends and goods ordered to ends fall within the formal range of will. -/
theorem faculty_reaches_means_and_ends
    {G : Type}
    (intrinsicallyGood instrumentallyGood underAspectOfGood inRange : G → Prop)
    (endGood means : G)
    (endInItself : intrinsicallyGood endGood)
    (forOther : instrumentallyGood means)
    (own : ∀ x, intrinsicallyGood x → underAspectOfGood x)
    (derivative : ∀ x, instrumentallyGood x → underAspectOfGood x)
    (faculty : ∀ x, underAspectOfGood x → inRange x) :
    inRange endGood ∧ inRange means := ⟨faculty endGood (own endGood endInItself), faculty means (derivative means forOther)⟩

/-- I-II.8.3. The decision to hire a doctor includes health as its reason, although the earlier desire for health can stand alone. -/
theorem willing_end_and_willing_means
    {Act G : Type}
    (seeks asReason : Act → G → Prop)
    (absolute later : Act)
    (health hireDoctor : G)
    (initial : seeks absolute health)
    (undetermined : ¬ seeks absolute hireDoctor)
    (consultation : seeks later hireDoctor)
    (medical : ∀ a, seeks a hireDoctor → asReason a health)
    (motive : ∀ a g, asReason a g → seeks a g) :
    seeks absolute health ∧ seeks later health ∧ seeks later hireDoctor ∧ absolute ≠ later := by
  have endAlso := motive later health (medical later consultation)
  exact ⟨initial, endAlso, consultation, fun eq => undetermined (eq ▸ consultation)⟩

end Aquinas.MoralObjects
