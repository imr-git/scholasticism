import Scholasticism.Aquinas.MoralAngerCauses

namespace Aquinas.MoralAngerEffects

/-- I-II.48.1. An imagined prospect can please before the perceived wrong has been removed. -/
theorem imagined_redress_gives_incomplete_delight
    {P : Type}
    (anticipates delights actualRedress settled : P → Prop)
    (p : P)
    (hope : anticipates p)
    (imagination : ∀ x, anticipates x → delights x)
    (absent : ¬ actualRedress p)
    (completion : ∀ x, settled x → actualRedress x) :
    delights p ∧ ¬ settled p := ⟨imagination p hope, fun h => absent (completion p h)⟩

/-- I-II.48.2. Aquinas explains anger’s bodily heat through the correspondence between pursuit in appetite and outward bodily motion. -/
theorem heat_of_anger_in_aquinas_physiology
    {P : Type}
    (angry pursues vehement bodilyHeat : P → Prop)
    (p : P)
    (passion : angry p)
    (presentWrong : ∀ x, angry x → pursues x ∧ vehement x)
    (correspondence : ∀ x, pursues x → vehement x → bodilyHeat x) :
    bodilyHeat p := correspondence p (presentWrong p passion).1 (presentWrong p passion).2

/-- I-II.48.3. Rational judgment depends in its exercise on sensory powers which bodily disturbance can impede. -/
theorem anger_can_disturb_judgment_indirectly
    {P : Type}
    (disturbed sensoryImpediment judgesFreely : P → Prop)
    (p : P)
    (passion : disturbed p)
    (organs : ∀ x, disturbed x → sensoryImpediment x)
    (assistance : ∀ x, judgesFreely x → ¬ sensoryImpediment x) :
    ¬ judgesFreely p := fun h => assistance p h (organs p passion)

/-- I-II.48.4. A person may fall silent either because judgment restrains speech or because disturbance obstructs its execution. -/
theorem two_routes_to_silence
    {P : Type}
    (restrains inhibited silent : P → Prop)
    (controlled overwhelmed : P)
    (judgment : restrains controlled)
    (disturbance : inhibited overwhelmed)
    (reason : ∀ x, restrains x → silent x)
    (organ : ∀ x, inhibited x → silent x)
    (speaksFreely : ¬ inhibited controlled) :
    silent controlled ∧ silent overwhelmed ∧ controlled ≠ overwhelmed := ⟨reason controlled judgment, organ overwhelmed disturbance, fun eq => speaksFreely (eq ▸ disturbance)⟩

end Aquinas.MoralAngerEffects
