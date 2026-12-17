import Scholasticism.Aquinas.MoralVirtueDivision

namespace Aquinas.MoralVirtuePassion

/-- I-II.59.1. A passion is an episodic movement of sensitive appetite and a habit is its abiding principle. -/
theorem passion_as_movement_differs_from_the_habit
    {D : Type}
    (passion episode abiding virtue : D → Prop)
    (x : D)
    (motion : passion x)
    (character : ∀ d, passion d → episode d)
    (principle : ∀ d, virtue d → abiding d)
    (distinction : ∀ d, episode d → ¬ abiding d) :
    ¬ virtue x := fun h => distinction x (character x motion) (principle x h)

/-- I-II.59.2. An ordered movement of sensitive appetite in the virtuous has the Peripatetic sense of passion while falling outside the Stoic sense of disorder. -/
theorem ordered_sensitive_movement_remains_a_passion
    {A : Type}
    (sensitive ordered disordered : A → Prop)
    (movement : A)
    (peripatetic : sensitive movement)
    (measured : ordered movement)
    (opposites : ∀ a, ordered a → ¬ disordered a) :
    ∃ a, sensitive a ∧ ¬ disordered a := ⟨movement, peripatetic, opposites movement measured⟩

/-- I-II.59.3. Sorrow at a present evil can follow rational detestation and accordingly be compatible with virtue. -/
theorem moderate_sorrow_follows_reason
    {A : Type}
    (sorrow followsReason compatible : A → Prop)
    (a : A)
    (grief : sorrow a)
    (detestation : followsReason a)
    (moderation : ∀ x, followsReason x → compatible x) :
    ¬ (∀ x, sorrow x → ¬ compatible x) := fun h => h a grief (moderation a detestation)

/-- I-II.59.4. An operation of will ordered by reason supplies a subject for moral virtue distinct from a sensitive passion. -/
theorem will_can_be_ordered_without_sensitive_movement
    {A : Type}
    (elicitedByWill rationallyOrdered moralMatter passion : A → Prop)
    (payment : A)
    (will : elicitedByWill payment)
    (justice : rationallyOrdered payment)
    (order : ∀ x, rationallyOrdered x → moralMatter x)
    (faculty : ∀ x, elicitedByWill x → ¬ passion x) :
    ∃ a, moralMatter a ∧ ¬ passion a := ⟨payment, order payment justice, faculty payment will⟩

/-- I-II.59.5. Making sensitive appetite entirely idle would frustrate the due exercise of its own act under reason. -/
theorem virtue_of_passion_orders_sensitive_exercise
    {A : Type}
    (exercised idle duePassion : A → Prop)
    (act : A)
    (obedience : exercised act)
    (regulation : ∀ x, exercised x → duePassion x)
    (inactivity : ∀ x, idle x → ¬ duePassion x) :
    ¬ idle act := fun h => inactivity act h (regulation act obedience)

end Aquinas.MoralVirtuePassion
