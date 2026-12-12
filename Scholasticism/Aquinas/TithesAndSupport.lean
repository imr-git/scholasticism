import Scholasticism.Aquinas.OfferingsAndFirstFruits

namespace Aquinas.TithesAndSupport

/-- II-II.87.1, co. An arithmetic example distinguishes the end of maintaining ministers from a particular conventional rate for the contribution. -/
theorem two_rates_can_meet_one_maintenance_requirement :
    ∃ r s : Nat, r ≠ s ∧ 10 ≤ 100 / r ∧ 10 ≤ 100 / s :=
  ⟨10, 5, by decide, by decide, by decide⟩

/-- II-II.87.2, co.. Aquinas places goods owned by the laity under the temporal goods that answer the minister’s spiritual service. -/
theorem the_ground_of_maintenance_extends_beyond_agricultural_gain
    {G : Type}
    (possessed temporalInKind liableForSupport : G → Prop)
    (inclusion : ∀ g, possessed g → temporalInKind g)
    (broadDebt : ∀ g, temporalInKind g → liableForSupport g) :
    ∀ g, possessed g → liableForSupport g := fun g h => broadDebt g (inclusion g h)

/-- II-II.87.3, co.. The right attached to spiritual office and the eventual use of the corporal goods can belong to different persons. -/
theorem material_use_of_tithes_can_extend_beyond_the_holder_of_the_right
    {P : Type}
    (holdsTitheRight mayUseProceeds : P → Prop)
    (layRecipient : P)
    (benefit : mayUseProceeds layRecipient)
    (layStatus : ¬ holdsTitheRight layRecipient) :
    ¬ (∀ p, mayUseProceeds p → holdsTitheRight p) := fun h => layStatus (h layRecipient benefit)

/-- II-II.87.4, co.. An ecclesiastical possession and a private inheritance give the same person different relations to a tithe. -/
theorem a_cleric_can_owe_a_tithe_on_private_property_under_another_title
    {P G : Type}
    (heldByOffice heldPrivately liable : P → G → Prop)
    (cleric : P)
    (benefice inheritance : G)
    (office : heldByOffice cleric benefice)
    (privateTitle : heldPrivately cleric inheritance)
    (exemption : ∀ p g, heldByOffice p g → ¬ liable p g)
    (privateDebt : ∀ p g, heldPrivately p g → liable p g) :
    ¬ liable cleric benefice ∧ liable cleric inheritance := ⟨exemption cleric benefice office, privateDebt cleric inheritance privateTitle⟩

end Aquinas.TithesAndSupport
