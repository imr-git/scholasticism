import Scholasticism.Aquinas.MoralKindsOfLaw

namespace Aquinas.MoralEffectsOfLaw

/-- I-II.92.1. Competent compliance with a regime ordered to the ruler’s interest may serve its aim while failing the measure of true common good. -/
theorem relative_fitness_for_a_regime_falls_short_of_unqualified_goodness
    {A : Type}
    (fitsRegime trueEnd absolutelyGood : A → Prop)
    (a : A)
    (effect : fitsRegime a)
    (endOfRegime : ¬ trueEnd a)
    (justice : ∀ x, absolutelyGood x → trueEnd x) :
    fitsRegime a ∧ ¬ absolutelyGood a := ⟨effect, fun h => endOfRegime (justice a h)⟩

/-- I-II.92.2. The division into virtuous, vicious and indifferent conduct yields command, prohibition and permission, with punishment considered separately as inducement. -/
theorem the_objects_of_prescription_explain_three_effects_of_law
    {A : Type}
    (good evil indifferent commands prohibits permits : A → Prop)
    (a : A)
    (division : good a ∨ evil a ∨ indifferent a)
    (positive : ∀ x, good x → commands x)
    (negative : ∀ x, evil x → prohibits x)
    (openMatter : ∀ x, indifferent x → permits x) :
    commands a ∨ prohibits a ∨ permits a := by
  rcases division with g | e | i
  · exact Or.inl (positive a g)
  · exact Or.inr (Or.inl (negative a e))
  · exact Or.inr (Or.inr (openMatter a i))

end Aquinas.MoralEffectsOfLaw
