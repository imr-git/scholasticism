import Aesop

namespace Suarez.Causes

/-- DM XVII.1, §§1–6. An efficient cause is a source whose action brings about an effect. A
    subject that merely receives a change and a goal that explains why an agent acts have
    different roles. A subordinate agent can genuinely produce an effect, and production need not
    involve movement from place to place. -/
theorem dm_17_01_efficient_origin {α : Type u}
    (activeSourceOfEffect actionPerformedBy produces efficientCause : α → α → Prop)
    (agent subject effect : α)
    (origin : activeSourceOfEffect agent effect)
    (action : ∀ x, activeSourceOfEffect x effect ↔ (∃ a, actionPerformedBy a x ∧ produces a effect))
    (efficiency : ∀ x, efficientCause x effect ↔ (∃ a, actionPerformedBy a x ∧ produces a effect))
    (receptivity : ¬ activeSourceOfEffect subject effect) :
    efficientCause agent effect ∧ ¬ efficientCause subject effect := by
  aesop

/-- DM XVII.2, §§2–7, 11, 15–21. An instrument can contribute directly to the very effect its
    user produces. The distinction turns on whether the effect falls within the agent’s own power
    or requires a higher agent to enable it to act beyond that power. Dependence on God therefore
    leaves room for created agents to act as principal causes. -/
theorem dm_17_02_principal_and_instrumental {α : Type u}
    (principalAgent reallyProduces proportionatePower strictInstrument : α → α → Prop)
    (subordinateToFirst : α → Prop)
    (a e : α)
    (principal : principalAgent a e ↔ reallyProduces a e ∧ proportionatePower a e)
    (instrument : strictInstrument a e → ¬ proportionatePower a e)
    (secondary : subordinateToFirst a ∧ reallyProduces a e ∧ proportionatePower a e) :
    subordinateToFirst a ∧ principalAgent a e ∧ ¬ strictInstrument a e := by
  aesop

/-- DM XVII.2, §§2–6, 17–22. A cause is secondary if it depends on a prior agent. A living thing
    that produces offspring of its own kind can still act by its own adequate power. Suárez calls
    it a principal cause in producing this effect, and a univocal cause because producer and
    product share a kind. These classifications answer different questions. -/
theorem dm_17_02_orders_of_secondary_agency {α : Type u}
    (dependsOnPriorAgent secondaryAgent : α → Prop)
    (producesSomethingOfItsOwnKind proportionatePower sameKindProducerOf principalAgentFor : α → α → Prop)
    (a e : α)
    (dependence : dependsOnPriorAgent a)
    (secondary : dependsOnPriorAgent a → secondaryAgent a)
    (production : producesSomethingOfItsOwnKind a e ∧ proportionatePower a e)
    (univocality : producesSomethingOfItsOwnKind a e → sameKindProducerOf a e)
    (power : producesSomethingOfItsOwnKind a e ∧ proportionatePower a e → principalAgentFor a e) :
    secondaryAgent a ∧ sameKindProducerOf a e ∧ principalAgentFor a e := by
  aesop

end Suarez.Causes
