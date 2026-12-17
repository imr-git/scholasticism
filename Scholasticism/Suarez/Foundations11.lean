/-! Arguments from Suárez, Disputation 11. Section and paragraph numbers follow Vetera Novis. -/

namespace Suarez

/-- DM 11.1 §§2–4, 8–12, 17–18. Something is bad for a subject in the relevant intrinsic sense when it
    lacks a feature it ought to have. Lacking something it was never due supplies no such defect. An
    action can be real and powerful while falling short of the standard governing it. -/
theorem evil_as_privation
    {α : Type u} {β : Type v}
    (subject : α)
    (dueToSubject present : α → β → Prop)
    (hasIntrinsicDefect : α → Prop)
    (privation : ∀ x, hasIntrinsicDefect x ↔ ∃ p, dueToSubject x p ∧ ¬ present x p)
    (integrity : ∀ p, dueToSubject subject p → present subject p)
    : ¬ hasIntrinsicDefect subject := by
  intro h
  obtain ⟨p, hd, hn⟩ := (privation _).mp h
  exact hn (integrity p hd)

/-- DM 11.1 §§8–12, 17–18. Heat can be good in its own respect and harmful to water. Harm to one thing
    and a defect in another are distinct claims. An intrinsic defect requires the absence of
    something due to the subject in the respect at issue. -/
theorem privation_and_harm_to_another
    {α : Type u}
    (heat water : α)
    (goodInItself evilInItself lacksDuePerfection : α → Prop)
    (harms : α → α → Prop)
    (intrinsicAlternatives : ∀ x, evilInItself x → goodInItself x ∨ lacksDuePerfection x)
    (inSameRespect : ∀ x, goodInItself x → ¬ evilInItself x)
    (opposition : goodInItself heat ∧ harms heat water)
    : (∀ x, evilInItself x → lacksDuePerfection x) ∧ (harms heat water ∧ ¬ evilInItself heat) := by
  constructor
  · intro x hx
    exact (intrinsicAlternatives _ hx).elim (fun h => (inSameRespect _ h hx).elim) id
  · exact ⟨opposition.2, inSameRespect _ opposition.1⟩

/-- DM 11.2 §§3–7. A fault is a defect in a free act or omission. A punishment is a further loss
    incurred on account of fault. To classify every relevant loss to a rational creature under one
    of these headings, Suárez adds a premise about providence. A natural loss considered on its own
    can escape the division. -/
theorem fault_and_punishment
    {α : Type u}
    (rationalEvil disorderedFreeAct incurredForFault fault punishment : α → Prop)
    (culpability : ∀ x, fault x ↔ disorderedFreeAct x)
    (penalty : ∀ x, punishment x ↔ ¬ disorderedFreeAct x ∧ incurredForFault x)
    (providence : ∀ x, rationalEvil x → ¬ disorderedFreeAct x → incurredForFault x)
    : ∀ x, rationalEvil x → (fault x ∨ punishment x) ∧ ¬ (fault x ∧ punishment x) := by
  intro x hx
  constructor
  · by_cases h : disorderedFreeAct x
    · exact Or.inl ((culpability _).mpr h)
    · exact Or.inr ((penalty _).mpr ⟨h, providence x hx h⟩)
  · intro h
    exact ((penalty _).mp h.2).1 ((culpability _).mp h.1)

/-- DM 11.3 §§2–6, 8, 12–18, 21–24. A lack presupposes a subject capable of the missing feature.
    Producing one feature can cause the loss of another, and a defective process can fail to produce
    what is due. The loss itself supplies neither a positive constituent nor an end simply as a
    loss. An agent can deliberately impose a loss for a therapeutic purpose. -/
theorem causes_of_evil
    {α : Type u}
    (evil good capable : α → Prop)
    (deprives arisesFrom incidentalEffect : α → α → Prop)
    (privation : ∀ e, evil e → ∃ s, deprives e s ∧ capable s)
    (subjectGood : ∀ s, capable s → good s)
    (production : ∀ e, evil e → ∃ a, arisesFrom e a)
    (incidental : ∀ e a, evil e → arisesFrom e a → incidentalEffect e a)
    : ∀ e, evil e → (∃ s, deprives e s ∧ good s) ∧ (∃ a, incidentalEffect e a) := by
  intro e h
  obtain ⟨s, hs, hc⟩ := privation _ h
  obtain ⟨a, ha⟩ := production _ h
  exact ⟨⟨s, hs, subjectGood _ hc⟩, ⟨a, incidental _ _ h ha⟩⟩

/-- DM 11.3 §§5–6, 12–18. When an agent introduces a feature incompatible with an earlier one, a single
    change explains both the new feature and the loss. The new feature is what the production
    directly brings about. A physician can nevertheless intend the associated loss as a means to
    recovery. -/
theorem incidental_production_of_a_privation
    {α : Type u}
    (agent form loss : α)
    (introduces follows incidental producesAsEnd : α → α → Prop)
    (action : introduces agent form)
    (opposedGoodLost : follows loss form)
    (directOutcome : ∀ a f e, introduces a f → follows e f → incidental a e)
    (endInItself : ∀ a e, incidental a e → ¬ producesAsEnd a e)
    : incidental agent loss ∧ ¬ producesAsEnd agent loss := by
  have incidentalLoss := directOutcome _ _ _ action opposedGoodLost
  exact ⟨incidentalLoss, endInItself _ _ incidentalLoss⟩

/-- DM 11.4 §§2–4. A subject possessing everything due to it is a counterexample to the claim that every
    being is bad simply in virtue of existing. Conversely, a lack can be called bad even though it
    has no positive existence in its own right. -/
theorem evil_is_not_a_transcendental
    {α : Type u}
    (intact privation : α)
    (being evil : α → Prop)
    (completeBeing : being intact ∧ ¬ evil intact)
    (lossOfSomethingDue : evil privation ∧ ¬ being privation)
    : ¬ (∀ x, being x → evil x) ∧ ¬ (∀ x, evil x → being x) := by
  exact ⟨fun h => completeBeing.2 (h _ completeBeing.1), fun h => lossOfSomethingDue.2 (h _ lossOfSomethingDue.1)⟩

end Suarez
