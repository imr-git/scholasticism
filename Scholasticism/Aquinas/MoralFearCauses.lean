import Scholasticism.Aquinas.MoralFearObjects

namespace Aquinas.MoralFearCauses

/-- I-II.43.1. Love makes a privation appear harmful, predisposing the lover to fear it when it approaches. -/
theorem love_disposes_agent_to_fear_loss
    {P G E : Type}
    (loves : P → G → Prop)
    (deprives : E → G → Prop)
    (appearsHarmful fears : P → E → Prop)
    (impending : E → Prop)
    (p : P)
    (g : G)
    (e : E)
    (love : loves p g)
    (loss : deprives e g)
    (approach : impending e)
    (disposition : ∀ x y z, loves x y → deprives z y → appearsHarmful x z)
    (threat : ∀ x z, appearsHarmful x z → impending z → fears x z) :
    fears p e := threat p e (disposition p g e love loss) approach

/-- I-II.43.2. Lack of defensive power and strength of the threatening source play different causal roles in anticipated harm. -/
theorem weakness_in_subject_and_strength_in_source
    {P E : Type}
    (weak : P → Prop)
    (strong : E → Prop)
    (difficultToRepel canInflict : P → E → Prop)
    (p : P)
    (e : E)
    (vulnerability : weak p)
    (power : strong e)
    (resistance : ∀ x y, weak x → strong y → difficultToRepel x y)
    (agency : ∀ x y, strong y → canInflict x y) :
    difficultToRepel p e ∧ canInflict p e := ⟨resistance p e vulnerability power, agency p e power⟩

end Aquinas.MoralFearCauses
