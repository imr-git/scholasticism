import Scholasticism.Aquinas.SpeechAndInstruction

namespace Aquinas.SignsAndWitness

/-- II-II.178.1, co.. Aquinas understands a miraculous effect as a publicly apparent ground for crediting supernatural teaching under a theological principle of confirmation. -/
theorem a_visible_effect_can_serve_the_confirmation_of_a_teachers_message
    {E P : Type}
    (visible supernatural : E → Prop)
    (confirms : E → P → Prop)
    (sign : E)
    (message : P)
    (appearance : visible sign)
    (source : supernatural sign)
    (appointment : ∀ e, visible e → supernatural e → confirms e message) :
    ∃ e, visible e ∧ confirms e message := ⟨sign, appearance, appointment sign appearance source⟩

/-- II-II.178.2, co.. Aquinas distinguishes confirmation of a truth taught from attestation of a particular person’s holiness. -/
theorem a_sign_confirming_a_doctrine_need_not_attest_the_sanctity_of_the_speaker
    {E P : Type}
    (confirmsTruth : E → Prop)
    (throughPerson attestsHoliness : E → P → Prop)
    (sign : E)
    (speaker : P)
    (teaching : confirmsTruth sign)
    (instrument : throughPerson sign speaker)
    (scopeOfSign : ¬ attestsHoliness sign speaker) :
    ¬ (∀ e p, confirmsTruth e → throughPerson e p → attestsHoliness e p) := fun h => scopeOfSign (h sign speaker teaching instrument)

end Aquinas.SignsAndWitness
