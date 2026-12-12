import Scholasticism.Aquinas.MoralConsent

namespace Aquinas.MoralUse

/-- I-II.16.1. A deed executed by a subordinate instrument is attributed principally to the power applying it. -/
theorem use_belongs_principally_to_will
    {P A : Type}
    (appliesTo : P → P → A → Prop)
    (executes principalUser : P → A → Prop)
    (will instrument : P)
    (a : A)
    (moves : appliesTo will instrument a)
    (operation : executes instrument a)
    (agency : ∀ p i x, appliesTo p i x → executes i x → principalUser p x) :
    ∃ i, executes i a ∧ principalUser will a := ⟨instrument, operation, agency will instrument a moves operation⟩

/-- I-II.16.2. The capacity to apply an instrument to an end involves control and knowledge of its reference to another. -/
theorem use_requires_rational_reference
    {P : Type}
    (uses controls knowsReference rational : P → Prop)
    (agent : P)
    (mastery : ∀ x, uses x → controls x)
    (direction : ∀ x, controls x → knowsReference x)
    (reason : ∀ x, knowsReference x → rational x)
    (h : uses agent) :
    rational agent := reason agent (direction agent (mastery agent h))

/-- I-II.16.3. Use refers an object to a further end, contrary to the defining condition of absolute finality. -/
theorem an_absolute_end_cannot_be_used_as_a_means
    {G : Type}
    (appliedFor subordinate : G → G → Prop)
    (last : G)
    (application : ∀ x y, appliedFor x y → subordinate x y)
    (finality : Aquinas.MoralCandidates.Final subordinate last) :
    ¬ (∃ g, appliedFor last g) := by
  intro h
  obtain ⟨g, hg⟩ := h
  exact finality g (application last g hg)

/-- I-II.16.4. Using reason in deliberation and using an executive power occupy opposite sides of the decision. -/
theorem executive_use_follows_choice
    {A : Type}
    (precedes : A → A → Prop)
    (considering choice acting : A)
    (rationalUse : precedes considering choice)
    (executiveUse : precedes choice acting)
    (strict : ∀ x y, precedes x y → ¬ precedes y x) :
    precedes considering choice ∧ precedes choice acting ∧ considering ≠ acting := by
  have prior := strict considering choice rationalUse
  exact ⟨rationalUse, executiveUse, fun eq => prior (eq ▸ executiveUse)⟩

end Aquinas.MoralUse
