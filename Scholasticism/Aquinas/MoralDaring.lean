import Scholasticism.Aquinas.MoralFearEffects

namespace Aquinas.MoralDaring

/-- I-II.45.1. Daring and fear concern the same kind of impending evil,
but the former approaches the danger and the latter retreats. -/
theorem fear_and_daring_pair :
    Aquinas.MoralPassions.paired .fear = some .daring ∧
    Aquinas.MoralPassions.objectOf .fear = Aquinas.MoralPassions.objectOf .daring := by decide

/-- I-II.45.2. The threatening thing is approached incidentally through pursuit of victory as a good. -/
theorem daring_derives_from_hope_of_overcoming
    {P E G : Type}
    (dares : P → E → Prop)
    (approachesFor : P → E → G → Prop)
    (hopesFor : P → G → Prop)
    (p : P)
    (e : E)
    (bold : dares p e)
    (endGood : ∀ x y, dares x y → ∃ g, approachesFor x y g)
    (pursuit : ∀ x y g, approachesFor x y g → hopesFor x g) :
    ∃ g, approachesFor p e g ∧ hopesFor p g := by
  obtain ⟨g, hg⟩ := endGood p e bold
  exact ⟨g, hg, pursuit p e g hg⟩

/-- I-II.45.3. Previous success or sufficient aid can alter the estimate of possibility on which daring depends. -/
theorem resources_support_daring_by_expectation
    {P : Type}
    (experienced aided expectsVictory hopeful emboldened : P → Prop)
    (p : P)
    (resource : experienced p ∨ aided p)
    (practice : ∀ x, experienced x → expectsVictory x)
    (assistance : ∀ x, aided x → expectsVictory x)
    (prospect : ∀ x, expectsVictory x → hopeful x)
    (courage : ∀ x, hopeful x → emboldened x) :
    emboldened p := courage p (prospect p (resource.elim (practice p) (assistance p)))

/-- I-II.45.4. A hasty estimate can overlook a difficulty which deliberation has already considered. -/
theorem surprise_distinguishes_rashness_from_fortitude
    {P : Type}
    (overlooked considered surprised persists : P → Prop)
    (rash steady : P)
    (hasMissed : overlooked rash)
    (prepared : considered steady)
    (unexpected : ∀ x, overlooked x → surprised x)
    (foresight : ∀ x, considered x → ¬ surprised x)
    (endurance : ∀ x, considered x → persists x) :
    surprised rash ∧ ¬ surprised steady ∧ persists steady := ⟨unexpected rash hasMissed, foresight steady prepared, endurance steady prepared⟩

end Aquinas.MoralDaring
