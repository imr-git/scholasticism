/-! Arguments from Suárez, Disputation 10. Section and paragraph numbers follow Vetera Novis. -/

namespace Suarez

/-- DM 10.1 §§12–21. A feature is good for a subject insofar as it is fitting for it. That suitability
    can make it desirable even if no one desires it. What suits a subject can also suit another, and
    in some cases the subject itself supplies what makes it good in the relevant respect. -/
theorem suitability_and_appetibility
    {α : Type u}
    (perfection bearer : α)
    (suitable goodFor desirableFor isDesiredBy : α → α → Prop)
    (fitting : suitable perfection bearer)
    (goodness : ∀ x y, goodFor x y ↔ suitable x y)
    (suitabilityMakesDesirable : ∀ x y, suitable x y → desirableFor x y)
    (withoutDesire : ¬ isDesiredBy perfection bearer)
    : goodFor perfection bearer ∧ desirableFor perfection bearer ∧ ¬ isDesiredBy perfection bearer := by
  exact ⟨(goodness _ _).mpr fitting, suitabilityMakesDesirable _ _ fitting, withoutDesire⟩

/-- DM 10.2 §§3–7, 19, 24–31. An object can be sought as a means to something else, because it gives
    pleasure, or because it is fitting in itself. The last category includes both natural
    suitability and moral rightness. The same object can be sought under more than one description. -/
theorem the_three_goods
    {α : Type u}
    (good soughtAsMeans soughtForPleasure instrumentallyGood pleasant fitting : α → Prop)
    (orientation : ∀ x, good x → soughtAsMeans x ∨ soughtForPleasure x ∨ fitting x)
    (means : ∀ x, soughtAsMeans x → instrumentallyGood x)
    (delight : ∀ x, soughtForPleasure x → pleasant x)
    : ∀ x, good x → instrumentallyGood x ∨ pleasant x ∨ fitting x := by
  intro x hx
  rcases orientation x hx with hu | hp | hf
  · exact Or.inl (means _ hu)
  · exact Or.inr (Or.inl (delight _ hp))
  · exact Or.inr (Or.inr hf)

/-- DM 10.3 §§3–9, 18–27. The argument assumes that everything that is has something fitting to its own
    nature and is suitable for something. It follows that everything in that domain is good in some
    respect. The standard varies with the kind of thing, down to the limited capacities of matter or
    a relation. -/
theorem convertible_goodness
    {α : Type u}
    (being good : α → Prop)
    (hasFittingPerfection suitedTo : α → α → Prop)
    (intrinsic : ∀ x, being x → ∃ p, hasFittingPerfection x p)
    (fittingFeatureSuffices : ∀ x p, hasFittingPerfection x p → good x)
    (goodRequiresBeing : ∀ x, good x → being x)
    (communication : ∀ x, being x → ∃ y, suitedTo x y)
    : (∀ x, good x ↔ being x) ∧ (∀ x, good x → ∃ y, suitedTo x y) := by
  constructor
  · intro x
    constructor
    · exact goodRequiresBeing x
    · intro hx
      obtain ⟨p, hp⟩ := intrinsic _ hx
      exact fittingFeatureSuffices _ _ hp
  · exact fun x h => communication _ (goodRequiresBeing _ h)

end Suarez
