import Batteries.Tactic.Classical
import Aesop

namespace Suarez.Accidents

/-- DM XLIII.1 §§6–11, 14–15. A power enables its bearer to bring about or to receive a change.
    Resistance that actively counteracts something belongs on the first side. When one feature simply
    excludes another, incompatibility by itself supplies no third kind of power. -/
theorem dm_43_1_active_or_passive {Capacity : Type u}
    (capacityForActivity initiates receives excludesByIncompatibility actsAsSource actsAsRecipient : Capacity
        → Prop)
    (p : Capacity)
    (roles_of_power : capacityForActivity p → initiates p ∨ receives p ∨ excludesByIncompatibility p)
    (incompatibility_alone : excludesByIncompatibility p → ¬ capacityForActivity p)
    (active_role : initiates p → actsAsSource p)
    (receptive_role : receives p → actsAsRecipient p)
    : capacityForActivity p → actsAsSource p ∨ actsAsRecipient p := by
  classical
  aesop

/-- DM XLIII.2 §§1–3, 14–20. The very capacity that produces an internal act can also receive that act.
    Thinking illustrates how the active and receptive roles can have one bearer. This argument leaves
    room for distinct powers wherever one only acts and the other only receives. -/
theorem dm_43_2_one_faculty_two_respects {Faculty : Type u} {Performance : Type v}
    (actsAsSource actsAsRecipient purelyActive : Faculty → Prop)
    (producesAct bearsAct : Faculty → Performance → Prop)
    (faculty : Faculty)
    (act : Performance)
    (other : Faculty)
    (one_capacity : producesAct faculty act ∧ bearsAct faculty act)
    (two_roles_active : producesAct faculty act → actsAsSource faculty)
    (two_roles_receptive : bearsAct faculty act → actsAsRecipient faculty)
    (exclusively_active : purelyActive other → ¬ actsAsRecipient other)
    : actsAsSource faculty ∧ actsAsRecipient faculty ∧ (purelyActive other → (faculty ≠ other)) := by
  classical
  aesop

/-- DM XLIII.3 §§1–6. A power in the strict sense is a quality whose primary role is to enable an
    operation directly. A thing’s substantial constitution may enable the operation more remotely. A
    quality that contributes only incidentally to producing an effect also falls outside this strict
    sense. -/
theorem dm_43_3_proximate_operative_principle {Principle : Type u}
    (operativeCapacity quality proximate orderedPrimarilyToOperation remoteOnly onlyIncidentallyActs :
        Principle → Prop)
    (p : Principle)
    (power_criterion : operativeCapacity p ↔ quality p ∧ proximate p ∧ orderedPrimarilyToOperation p)
    (remote_source : remoteOnly p → ¬ proximate p)
    (incidental_contribution : onlyIncidentallyActs p → ¬ orderedPrimarilyToOperation p)
    : (remoteOnly p ∨ onlyIncidentallyActs p) → ¬ operativeCapacity p := by
  classical
  aesop

/-- DM XLIII.4 §§4–7, 10–16, 22–25. What a capacity is naturally for depends on the act it enables. The
    bearer can acquire that capacity from an external source. Suárez also distinguishes a creature’s
    real capacity to receive a divinely produced effect from the bare logical consistency of a
    description. -/
theorem dm_43_4_natural_to_act {Capacity : Type u}
    (categoricalPower definedByCharacteristicAct naturallyDirectedToExercise externallyConferred
        innateToSubject capacityToReceiveDivineAction positiveCapacity receptiveInNature mereConsistency :
        Capacity → Prop)
    (p q : Capacity)
    (characteristic_role : categoricalPower p → definedByCharacteristicAct p)
    (natural_end : definedByCharacteristicAct p → naturallyDirectedToExercise p)
    (external_origin : externallyConferred p → ¬ innateToSubject p)
    (capacity_to_receive : capacityToReceiveDivineAction q → positiveCapacity q)
    (real_receptivity : capacityToReceiveDivineAction q → receptiveInNature q)
    (stronger_than_consistency : receptiveInNature q → ¬ mereConsistency q)
    : ((categoricalPower p ∧ externallyConferred p → naturallyDirectedToExercise p ∧ ¬ innateToSubject p) ∧
        (capacityToReceiveDivineAction q → positiveCapacity q)) ∧ (capacityToReceiveDivineAction q → ¬
        mereConsistency q) := by
  classical
  aesop

/-- DM XLIII.5 §§2–7, 10–14. The characteristic act of an active power proceeds from it. The
    characteristic act of a receptive power occurs in and modifies it. For an agent, exercising a power
    is immediate even when the agent’s ultimate aim is a further effect. -/
theorem dm_43_5_correlative_acts {Entity : Type u}
    (actsAsSource actsAsRecipient operativePower receptivePower power : Entity → Prop)
    (corresponds proceedsFrom realizesCapacity characteristicExercise fitsCapacity : Entity → Entity → Prop)
    (p a : Entity)
    (production_by_power : corresponds p a ∧ actsAsSource p → proceedsFrom a p)
    (reception_by_power : corresponds p a ∧ actsAsRecipient p → realizesCapacity a p)
    (characteristic_pair : corresponds p a ∧ (actsAsSource p ∨ actsAsRecipient p))
    (productive_exercise : operativePower p → (∃ t, proceedsFrom t p ∧ characteristicExercise t p))
    (receptive_exercise : receptivePower p → (∃ t, realizesCapacity t p ∧ characteristicExercise t p))
    (division_of_powers : power p → operativePower p ∨ receptivePower p)
    (distinct_and_proportionate : characteristicExercise a p → fitsCapacity a p ∧ (a ≠ p))
    : (proceedsFrom a p ∨ realizesCapacity a p) ∧ ((power p → (∃ t, characteristicExercise t p)) ∧
        (characteristicExercise a p → fitsCapacity a p ∧ (a ≠ p))) := by
  classical
  aesop

/-- DM XLIII.6 §§2–9, 14–20, 25–26. An active capacity can explain its exercise even when both exist at
    the same time. A receptive capacity, by contrast, can be defined by the act that completes it.
    Causal priority, priority in definition and temporal priority are separate claims. -/
theorem dm_43_6_orders_of_priority {Entity : Type u}
    (whollyDirectedOutward : Entity → Prop)
    (activeCause efficientCause explanatorilyPrior receptiveFor definedThrough completedBy simultaneous
        earlier activeExercise addsAnIntrinsicFeature receptiveAct presupposesPower laterThan : Entity →
        Entity → Prop)
    (p a q b : Entity)
    (production_order : activeCause p a → efficientCause p a)
    (explanatory_priority : efficientCause p a → explanatorilyPrior p a)
    (definition_by_act : receptiveFor q b → definedThrough q b ∧ completedBy q b)
    (simultaneity : simultaneous p a → ¬ earlier p a)
    (external_effect : activeExercise p a ∧ whollyDirectedOutward a → ¬ addsAnIntrinsicFeature a p)
    (reception_requires_capacity : receptiveAct q b → presupposesPower b q)
    (dependence_precludes_priority : presupposesPower b q → ¬ laterThan q b)
    : ((activeCause p a ∧ simultaneous p a → explanatorilyPrior p a ∧ ¬ earlier p a) ∧ (receptiveFor q b →
        definedThrough q b ∧ completedBy q b)) ∧ ((activeExercise p a ∧ whollyDirectedOutward a → ¬
        addsAnIntrinsicFeature a p) ∧ (receptiveAct q b → ¬ laterThan q b)) := by
  classical
  aesop

end Suarez.Accidents
