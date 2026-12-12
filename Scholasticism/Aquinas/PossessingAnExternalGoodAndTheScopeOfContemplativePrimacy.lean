import Scholasticism.Aquinas.ContemplationAndItsLimits

namespace Aquinas.PossessingAnExternalGoodAndTheScopeOfContemplativePrimacy

/-- I–II.3.5 ad 2, Leonine VI p.31 apparatus delta. With habet in P, L and a, allow a practical intellect actually to have the good. Possession of it does not relocate the object into the subject. -/
theorem possessing_an_external_good_can_leave_the_operation_of_possession_distinct_from_its_object
    {A G : Type} (practical contemplation : A) (product truth : G)
    (hasInAct : A → G → Prop) (isInternal : A → G → Prop)
    (possession : hasInAct practical product) (external : ¬ isInternal practical product)
    (vision : hasInAct contemplation truth) (immanent : isInternal contemplation truth) :
    (∃ a g, hasInAct a g ∧ ¬ isInternal a g) ∧
      (∃ a g, hasInAct a g ∧ isInternal a g) ∧ ¬ (∀ a g, hasInAct a g → isInternal a g) :=
  ⟨⟨practical, product, possession, external⟩, ⟨contemplation, truth, vision, immanent⟩,
    fun rule => external (rule _ _ possession)⟩

/-- I–II.3.5 co., Leonine VI p.31 apparatus gamma. Pa adds principaliter after tota. The added qualification considered on its own does not yield the exclusion present in tota. -/
theorem primacy_by_itself_leaves_open_whether_another_activity_also_contributes
    : ∃ (primary contributing : Bool → Bool → Prop),
      (∀ s a, primary s a ↔ a = true) ∧ (∀ s, contributing s true) ∧
      contributing true false ∧ ¬ contributing false false := by
  exact ⟨fun _ a => a = true, fun s a => a = true ∨ s = true, fun _ _ => Iff.rfl,
    fun _ => Or.inl rfl, Or.inr rfl, by decide⟩

end Aquinas.PossessingAnExternalGoodAndTheScopeOfContemplativePrimacy
