import Aesop

namespace Suarez.Causes

/-- DM XX.1, §§8–16, 18, 22, 29. The first material subject cannot come into existence by a
    change in earlier matter. If it owes its entire existence to the first productive cause, its
    origin is a case of creation. An actual case establishes possibility. To conclude that all
    dependent beings have one creator requires an additional argument for the uniqueness of the
    first cause. -/
theorem dm_20_01_origin_of_participated_being {α : Type u}
    (receivesWholeBeingFrom presupposesSubject createdBy canBeCreatedBy : α → α → Prop)
    (m first : α)
    (origin : receivesWholeBeingFrom m first)
    (subject : ¬ (∃ s, presupposesSubject m s))
    (division : receivesWholeBeingFrom m first → createdBy m first ∨ (∃ s, presupposesSubject m s))
    (actual_possible : createdBy m first → canBeCreatedBy m first) :
    createdBy m first ∧ canBeCreatedBy m first := by
  aesop

/-- DM XX.1, §§8, 18, 22, 29. The example of matter alone cannot establish the origin of all
    dependent things. Supply two further premises. All things that receive their existence have
    one first productive source, and their origin from this source presupposes no independently
    existing material. Their dependence at that origin then meets the account of creation. -/
theorem dm_20_01_one_first_creator {α : Type u}
    (receivesExistenceFromAnother : α → Prop)
    (receivesEntireBeingFrom independentlyPresupposedAtOrigin createdAtOriginBy : α → α → Prop)
    (first : α)
    (universal : ∀ x, receivesExistenceFromAnother x → receivesEntireBeingFrom x first)
    (firstness : ∀ x, receivesEntireBeingFrom x first → ¬ (∃ m, independentlyPresupposedAtOrigin m x))
    (creation : ∀ x, receivesEntireBeingFrom x first ∧ ¬ (∃ m, independentlyPresupposedAtOrigin m x) → createdAtOriginBy x first) :
    ∀ x, receivesExistenceFromAnother x → createdAtOriginBy x first := by
  intro x hx
  have he := universal x hx
  exact creation x ⟨he, firstness x he⟩

/-- DM XX.2, §§20–25, 36–43. Creating means supplying the entire thing without presupposing
    material supplied by another created cause. Suárez thinks it probable that doing this as
    principal agent requires unlimited power, which excludes every finite agent. He distinguishes
    the strength of that argument about possible powers from the evidence about actual cases. -/
theorem dm_20_02_power_to_create {α : Type u}
    (principallyCreates givesEntireExistenceWithoutPriorMaterial : α → α → Prop)
    (unlimitedPower createdAgent divineAgent : α → Prop)
    (a e : α)
    (entire : principallyCreates a e → givesEntireExistenceWithoutPriorMaterial a e)
    (power : givesEntireExistenceWithoutPriorMaterial a e → unlimitedPower a)
    (creature : createdAgent a → ¬ unlimitedPower a)
    (uniqueness : unlimitedPower a → divineAgent a) :
    (principallyCreates a e → divineAgent a) ∧ (createdAgent a → ¬ principallyCreates a e) := by
  aesop

/-- DM XX.3, §§1–2, 7–11. No creature has the natural power to create. Suárez nevertheless judges
    it more probable that God could enable an already existing creature to contribute
    instrumentally to a creation. The instrument would have to exist in order to act. It
    therefore could not contribute to its own first creation. -/
theorem dm_20_03_instrument_of_creation {α : Type u}
    (naturalInstrumentOfCreation raisedBeyondNaturalPower canServeAsInstrument instrumentOfFirstCreation : α → α → Prop)
    (hasNaturalPowerToCreate existsBeforeItFirstExists : α → Prop)
    (i e : α)
    (natural_limit : naturalInstrumentOfCreation i e → hasNaturalPowerToCreate i)
    (finite : ¬ hasNaturalPowerToCreate i)
    (elevation : raisedBeyondNaturalPower i e → canServeAsInstrument i e)
    (presupposition : instrumentOfFirstCreation i i → existsBeforeItFirstExists i)
    (priority : ¬ existsBeforeItFirstExists i) :
    ¬ naturalInstrumentOfCreation i e ∧ (raisedBeyondNaturalPower i e → canServeAsInstrument i e) ∧ ¬ instrumentOfFirstCreation i i := by
  aesop

/-- DM XX.4, §§10–17. From the creature’s side, being created is a real way it depends on its
    producer. Suárez distinguishes that dependence from the thing produced, while denying that it
    could exist separately. Creation presupposes no underlying subject that changes. We can
    describe its direction toward the creator in relational terms. -/
theorem dm_20_04_created_dependence {α : Type u}
    (createdDependenceOf wayOfDependingOnSource modallyDistinct presupposesSubject : α → α → Prop)
    (canExistOnItsOwn genuineChange : α → Prop)
    (d e : α)
    (origin : createdDependenceOf d e)
    (mode : createdDependenceOf d e → wayOfDependingOnSource d e)
    (modal : wayOfDependingOnSource d e → modallyDistinct d e ∧ ¬ canExistOnItsOwn d)
    (subject : createdDependenceOf d e → ¬ (∃ s, presupposesSubject d s))
    (change : genuineChange d → (∃ s, presupposesSubject d s)) :
    modallyDistinct d e ∧ ¬ canExistOnItsOwn d ∧ ¬ genuineChange d := by
  aesop

/-- DM XX.5, §§6–11. Something is created if its whole existence comes from its producer without
    a prior subject. Suárez argues that God could freely give existence in this way even to a
    creature whose duration had no first instant. An eternal existence that the creature
    possessed of intrinsic necessity would conflict with this dependence. -/
theorem dm_20_05_novelty_of_creation {α : Type u}
    (created receivesBeingWithoutSubject freelyProducedWithoutTemporalBeginning beginsInTime eternalByItsOwnNecessity : α → Prop)
    (e : α)
    (dependence : created e ↔ receivesBeingWithoutSubject e)
    (hypothesis : freelyProducedWithoutTemporalBeginning e)
    (eternal : freelyProducedWithoutTemporalBeginning e → receivesBeingWithoutSubject e ∧ ¬ beginsInTime e)
    (intrinsic : eternalByItsOwnNecessity e → ¬ receivesBeingWithoutSubject e) :
    created e ∧ ¬ beginsInTime e ∧ ¬ eternalByItsOwnNecessity e := by
  aesop

end Suarez.Causes
