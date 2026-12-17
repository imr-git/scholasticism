import Scholasticism.Aquinas.MoralCapitalVices

namespace Aquinas.MoralWounds

/-- I-II.85.1. Acts disposing a person toward one contrary weaken readiness for its opposite. -/
theorem contrary_practice_weakens_inclination_to_virtue
    {A : Type}
    (sins inclinesContrary lessReadyForVirtue : A → Prop)
    (a : A)
    (exercise : sins a)
    (formation : ∀ x, sins x → inclinesContrary x)
    (opposites : ∀ x, inclinesContrary x → lessReadyForVirtue x) :
    lessReadyForVirtue a := opposites a (formation a exercise)

/-- I-II.85.2. Additional hindrances can reduce facility while the rational nature that grounds inclination to virtue persists. -/
theorem impediments_leave_the_natural_root_of_virtue
    {A : Type}
    (rational retainsRoot impeded : A → Prop)
    (a : A)
    (nature : rational a)
    (obstacle : impeded a)
    (foundation : ∀ x, rational x → retainsRoot x) :
    impeded a ∧ retainsRoot a := ⟨obstacle, foundation a nature⟩

/-- I-II.85.3. Loss of order in reason, will and the two sensitive appetites yields four different descriptions of disorder. -/
theorem four_wounds_answer_to_four_powers
    {A : Type}
    (losesOrder : A → Prop)
    (dulledReason perverseWill weakIrascible unruledDesire : A → Prop)
    (a : A)
    (wound : losesOrder a)
    (cognition : ∀ x, losesOrder x → dulledReason x)
    (volition : ∀ x, losesOrder x → perverseWill x)
    (firmness : ∀ x, losesOrder x → weakIrascible x)
    (moderation : ∀ x, losesOrder x → unruledDesire x) :
    dulledReason a ∧ perverseWill a ∧ weakIrascible a ∧ unruledDesire a := ⟨cognition a wound, volition a wound, firmness a wound, moderation a wound⟩

/-- I-II.85.4. The privation of an act’s due order can coexist with the order proper to the underlying created nature. -/
theorem disorder_in_action_presupposes_the_natural_subject
    {A : Type}
    (created naturalOrder dueActOrder sinful : A → Prop)
    (a : A)
    (being : created a)
    (fault : sinful a)
    (constitution : ∀ x, created x → naturalOrder x)
    (privation : ∀ x, sinful x → ¬ dueActOrder x) :
    naturalOrder a ∧ ¬ dueActOrder a := ⟨constitution a being, privation a fault⟩

/-- I-II.85.5. On Aquinas’s creation premises, loss of original justice removes the protection of bodily life and exposes its corruptible matter. -/
theorem loss_of_a_preserving_gift_can_account_for_mortality
    {A : Type}
    (losesJustice losesProtection corruptible exposed : A → Prop)
    (a : A)
    (fall : losesJustice a)
    (material : corruptible a)
    (gift : ∀ x, losesJustice x → losesProtection x)
    (vulnerability : ∀ x, corruptible x → losesProtection x → exposed x) :
    exposed a := vulnerability a material (gift a fall)

/-- I-II.85.6. A body corruptible in its material constitution can be preserved through a superadded gift. -/
theorem material_corruptibility_and_original_preservation_can_coexist
    {A : Type}
    (corruptibleByMatter givenPreservation preserved : A → Prop)
    (a : A)
    (composition : corruptibleByMatter a)
    (institution : givenPreservation a)
    (efficacy : ∀ x, givenPreservation x → preserved x) :
    ∃ x, corruptibleByMatter x ∧ preserved x := ⟨a, composition, efficacy a institution⟩

end Aquinas.MoralWounds
