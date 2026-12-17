import Scholasticism.Aquinas.MoralFearCauses

namespace Aquinas.MoralFearEffects

/-- I-II.44.1. Perceived weakness before an imminent evil narrows the range of action toward which appetite extends. -/
theorem fear_contracts_through_perceived_weakness
    {P : Type}
    (fears perceivesWeakness narrowed contracts : P → Prop)
    (p : P)
    (fear : fears p)
    (resistance : ∀ x, fears x → perceivesWeakness x)
    (ability : ∀ x, perceivesWeakness x → narrowed x)
    (withdrawal : ∀ x, narrowed x → contracts x) :
    contracts p := withdrawal p (ability p (resistance p fear))

/-- I-II.44.2. Fear can motivate consultation while distorted estimates compromise the quality of the judgment. -/
theorem seeking_counsel_and_judging_well
    {P : Type}
    (fears regardsAsGrave seeksAdvice exaggerates judgesAccurately : P → Prop)
    (p : P)
    (fear : fears p)
    (magnitude : ∀ x, fears x → regardsAsGrave x)
    (uncertainty : ∀ x, regardsAsGrave x → seeksAdvice x)
    (distortion : exaggerates p)
    (judgment : ∀ x, exaggerates x → ¬ judgesAccurately x) :
    seeksAdvice p ∧ ¬ judgesAccurately p := ⟨uncertainty p (magnitude p fear), judgment p distortion⟩

/-- I-II.44.3. On Aquinas’s bodily account withdrawal of heat from the extremities weakens the power holding the limbs firm. -/
theorem trembling_in_aquinas_physiology
    {P : Type}
    (fear withdrawsHeat weakened trembles : P → Prop)
    (p : P)
    (passion : fear p)
    (contraction : ∀ x, fear x → withdrawsHeat x)
    (organ : ∀ x, withdrawsHeat x → weakened x)
    (sign : ∀ x, weakened x → trembles x) :
    trembles p := sign p (organ p (contraction p passion))

/-- I-II.44.4. Moderate fear can support work through care while overwhelming fear can prevent deliberative action. -/
theorem moderate_and_overwhelming_fear
    {P : Type}
    (moderate extreme careful disoriented aided hindered : P → Prop)
    (x y : P)
    (measure : moderate x)
    (excess : extreme y)
    (attention : ∀ p, moderate p → careful p)
    (advantage : ∀ p, careful p → aided p)
    (disturbance : ∀ p, extreme p → disoriented p)
    (judgment : ∀ p, disoriented p → hindered p) :
    aided x ∧ hindered y := ⟨advantage x (attention x measure), judgment y (disturbance y excess)⟩

end Aquinas.MoralFearEffects
