import Aesop

namespace Suarez.Causes

/-- DM XII.1, §§5–7, 25–26, 30–33. A change can start from a lack. A person who learns once
    lacked that knowledge, but the lack contributed nothing to the knowledge acquired. Suárez
    calls the starting point a principle. Every cause is a principle, and the example explains
    why the converse fails. The divine processions raise a further question about positive
    principles. -/
theorem dm_12_01_priority_and_causation {α : Type u}
    (causes principle contributesToExistence : α → α → Prop)
    (p change : α)
    (cause_principle : ∀ x y, causes x y → principle x y)
    (communication : ∀ x y, causes x y → contributesToExistence x y)
    (starting_point : principle p change)
    (privation : ¬ contributesToExistence p change) :
    (∀ x y, causes x y → principle x y) ∧ (∃ x, principle x change ∧ ¬ causes x change) := by
  aesop

/-- DM XII.2, §§4, 7–9, 12. Two descriptions can imply one another without either thing
    contributing to the other’s existence. A cause in the strict sense contributes to the
    existence or constitution of something distinct from itself. A thing’s constituents can make
    that contribution from within, as can an agent that produces it. -/
theorem dm_12_02_dependence_in_being {α : Type u}
    (causes principle contributesToExistence dependsForExistenceOn distinctBeing : α → α → Prop)
    (x y : α)
    (definition : causes x y ↔ principle x y ∧ contributesToExistence x y)
    (participation : contributesToExistence x y → dependsForExistenceOn y x ∧ distinctBeing y x)
    (correlation_only : ¬ dependsForExistenceOn y x) :
    ¬ causes x y := by
  aesop

/-- DM XII.2, §§4–8. The same dependence can be described from either side. A principle counts as
    a cause when something owes its distinct being to that principle’s own contribution.
    Conversely, if the recipient owes its being to the source in this way, the source meets both
    requirements for a cause. -/
theorem dm_12_02_communication_and_dependence {α : Type u}
    (causes principleOf communicatesBeingPerSe receivesDistinctBeingFrom dependsForBeingOn : α → α → Prop)
    (x y : α)
    (proper_cause : causes x y ↔ principleOf x y ∧ communicatesBeingPerSe x y)
    (communication : communicatesBeingPerSe x y → receivesDistinctBeingFrom y x)
    (reception : receivesDistinctBeingFrom y x → principleOf x y ∧ communicatesBeingPerSe x y)
    (dependence : dependsForBeingOn y x ↔ receivesDistinctBeingFrom y x) :
    causes x y ↔ dependsForBeingOn y x := by
  aesop

/-- DM XII.3, §§2–3, 10–12, 19–21. Ask what an effect is made of, what makes it the kind of thing
    it is, what produces it, and what it is for. The first two questions concern its
    constituents, matter and form. The other two concern its producer and its end. These four
    roles admit subdivisions, and one thing can fill more than one role. -/
theorem dm_12_03_four_causal_roles {α : Type u}
    (causes intrinsic extrinsic matter form agent endFor : α → α → Prop)
    (x e : α)
    (division : causes x e ↔ intrinsic x e ∨ extrinsic x e)
    (constituents : intrinsic x e ↔ matter x e ∨ form x e)
    (external_roles : extrinsic x e ↔ agent x e ∨ endFor x e) :
    causes x e ↔ (matter x e ∨ form x e) ∨ agent x e ∨ endFor x e := by
  aesop

end Suarez.Causes
