import Scholasticism.Aquinas.UndueFormsOfWorship

namespace Aquinas.IdolatryAndHonor

/-- II-II.94.1, co.. The sign may depict a person or natural thing, while the object of divine honor remains a creature. -/
theorem a_represented_creature_can_be_the_undue_recipient_of_divine_honor
    {S P : Type}
    (represents : S → P → Prop)
    (givesDivineHonorTo : S → P → Prop)
    (entitled : P → Prop)
    (image : S)
    (creature god : P)
    (recipient : represents image creature)
    (honor : givesDivineHonorTo image creature)
    (unique : ∀ p, entitled p → p = god)
    (created : creature ≠ god) :
    ∃ p, represents image p ∧ givesDivineHonorTo image p ∧ ¬ entitled p := ⟨creature, recipient, honor, fun h => created (unique creature h)⟩

/-- II-II.94.2, co.. Aquinas grants appropriate reverence to superiors while reserving divine honor to the unique first principle. -/
theorem superiority_over_someone_does_not_establish_a_claim_to_divine_worship
    {P : Type}
    (superior dueLatria : P → Prop)
    (ruler god : P)
    (authority : superior ruler)
    (created : ruler ≠ god)
    (divineHonor : ∀ p, dueLatria p → p = god) :
    ¬ (∀ p, superior p → dueLatria p) := fun h => created (divineHonor ruler (h ruler authority))

/-- II-II.94.3, co.. The object of idolatry and an agent’s knowing contempt ground distinct comparisons of gravity. -/
theorem gravity_by_object_and_culpability_of_the_agent_can_order_cases_differently
    {A : Type}
    (graverObject graverForAgent : A → A → Prop)
    (idolAct deliberateCorruption : A)
    (objectOrder : graverObject idolAct deliberateCorruption)
    (subjective : graverForAgent deliberateCorruption idolAct)
    (asymmetric : ∀ a c, graverForAgent a c → ¬ graverForAgent c a) :
    ¬ (∀ a c, graverObject a c → graverForAgent a c) := fun h => asymmetric deliberateCorruption idolAct subjective (h idolAct deliberateCorruption objectOrder)

/-- II-II.94.4, co.. Aquinas reads Wisdom’s accounts of affection, attractive images and ignorance as dispositions, distinguishing a further completing cause in his theology. -/
theorem disposition_and_completion_need_not_be_the_same_causal_contribution
    {C : Type}
    (prepares completes : C → Prop)
    (humanAttachment allegedAgency : C)
    (preparation : prepares humanAttachment)
    (limited : ¬ completes humanAttachment)
    (completion : completes allegedAgency) :
    ∃ c d, prepares c ∧ completes d ∧ c ≠ d := ⟨humanAttachment, allegedAgency, preparation, completion, fun h => limited (h.symm ▸ completion)⟩

end Aquinas.IdolatryAndHonor
