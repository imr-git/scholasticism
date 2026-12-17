/-! Arguments from Suárez, Disputation 3. Section and paragraph numbers follow Vetera Novis. -/

namespace Suarez

/-- DM 3.1 §§5–6, 8–12. A further positive feature wholly distinct in essence from being would itself
    have to be something. This rules out treating the attributes of being as additions of that sort.
    They can still tell us something about an object through a negation or through how the object
    stands to something else. -/
theorem attributes_of_being
    {α : Type u}
    (positive essentiallyDistinctAttribute includesBeingEssentially : α → Prop)
    (transcendence : ∀ x, positive x → includesBeingEssentially x)
    (attributeExcludesSubject : ∀ x, essentiallyDistinctAttribute x → ¬ includesBeingEssentially x)
    : ¬ ∃ x, positive x ∧ essentiallyDistinctAttribute x := by
  intro h
  obtain ⟨x, hp, hs⟩ := h
  exact attributeExcludesSubject x hs (transcendence x hp)

/-- DM 3.1 §§5–6, 10–12. Gold can be genuine gold and form one thing before anyone judges it to be so. A
    fact about its lack of division or its suitability for comparison can make the judgment correct
    without adding a further item within the gold. -/
theorem grounded_attribute_without_a_new_entity
    {α : Type u}
    (gold : α)
    (realThing actuallyUndivided one judgedByAThinker : α → Prop)
    (entity : realThing gold)
    (undivided : actuallyUndivided gold)
    (withoutThought : ¬ judgedByAThinker gold)
    (basisForUnity : ∀ x, realThing x → actuallyUndivided x → one x)
    : ∃ x, one x ∧ ¬ judgedByAThinker x := by
  exact ⟨gold, basisForUnity _ entity undivided, withoutThought⟩

/-- DM 3.2 §§3–9. Suárez derives three attributes from a division of cases. One expresses a thing’s lack
    of internal division. The other two concern its relation to a capacity with unrestricted scope,
    either understanding or desire. These yield truth and goodness. The terms “thing” and
    “something” supply no further case. -/
theorem three_transcendental_properties
    {α : Type u}
    (one truth good : α)
    (proper absolute intellectual appetitive : α → Prop)
    (ways : ∀ x, proper x → absolute x ∨ intellectual x ∨ appetitive x)
    (undivided : ∀ x, absolute x → x = one)
    (intellect : ∀ x, intellectual x → x = truth)
    (appetite : ∀ x, appetitive x → x = good)
    (instances : proper one ∧ proper truth ∧ proper good)
    : ∀ x, proper x ↔ x = one ∨ x = truth ∨ x = good := by
  intro x
  constructor
  · intro hx
    rcases ways x hx with ha | hi | hw
    · exact Or.inl (undivided _ ha)
    · exact Or.inr (Or.inl (intellect _ hi))
    · exact Or.inr (Or.inr (appetite _ hw))
  · rintro (rfl | rfl | rfl)
    · exact instances.1
    · exact instances.2.1
    · exact instances.2.2

/-- DM 3.2 §§7–10. Suárez explains unity without reference to a mind, truth by reference to
    understanding, and goodness by reference to desire. Given his premises that the nonrelational is
    explanatorily prior to the relational and that understanding is prior to desire, unity comes
    first, then truth, then goodness. This order concerns explanation. -/
theorem order_of_transcendentals
    {α : Type u}
    (unity truth goodness : α)
    (absolute relative intellectual appetitive : α → Prop)
    (prior : α → α → Prop)
    (conditions : absolute unity ∧ relative truth ∧ intellectual truth ∧ appetitive goodness)
    (nonrelationalPriority : ∀ a b, absolute a → relative b → prior a b)
    (understandingBeforeDesire : ∀ a b, intellectual a → appetitive b → prior a b)
    (transitive : ∀ a b c, prior a b → prior b c → prior a c)
    : prior unity truth ∧ prior truth goodness ∧ prior unity goodness := by
  have first := nonrelationalPriority _ _ conditions.1 conditions.2.1
  have second := understandingBeforeDesire _ _ conditions.2.2.1 conditions.2.2.2
  exact ⟨first, second, transitive _ _ _ first second⟩

/-- DM 3.2 §§3, 7–9. Even if being one, being true and being good apply to exactly the same things,
    their meanings differ. Unity expresses an internal condition. Truth and goodness refer to
    different capacities, understanding and desire. -/
theorem three_formally_distinct_properties
    {α : Type u}
    (one truth goodness : α)
    (connotesIntellect connotesAppetite : α → Prop)
    (unityAbsolute : ¬ connotesIntellect one ∧ ¬ connotesAppetite one)
    (truthMark : connotesIntellect truth ∧ ¬ connotesAppetite truth)
    (goodMark : connotesAppetite goodness)
    : one ≠ truth ∧ one ≠ goodness ∧ truth ≠ goodness := by
  exact ⟨fun h => unityAbsolute.1 (h ▸ truthMark.1), fun h => unityAbsolute.2 (h ▸ goodMark), fun h => truthMark.2 (h ▸ goodMark)⟩

/-- DM 3.3 §§2–3, 6–11. A direct proof uses premises about the object or about a previously established
    attribute. A reductio shows that denying a proposed conclusion commits one to both asserting and
    denying the same predicate in the same respect. Noncontradiction licenses the last step. The
    particular premises still do the work of reaching the contradiction. -/
theorem noncontradiction_in_reductio
    {α : Type u}
    (thesis : Prop)
    (holds : α → Prop)
    (witness : α)
    (affirmation : ¬ thesis → holds witness)
    (denial : ¬ thesis → ¬ holds witness)
    : thesis := by
  apply Classical.byContradiction
  intro h
  exact denial h (affirmation h)

end Suarez
