import Scholasticism.Aquinas.MoralAnger

namespace Aquinas.MoralAngerCauses

/-- I-II.47.1. Anger seeks redress for a perceived injury relating to the person who seeks it. -/
theorem anger_takes_the_injury_personally
    {P E : Type}
    (angryOver seeksRedress concerns : P → E → Prop)
    (p : P)
    (e : E)
    (object : ∀ x y, angryOver x y → seeksRedress x y)
    (injury : ∀ x y, seeksRedress x y → concerns x y)
    (unrelated : ¬ concerns p e) :
    ¬ angryOver p e := fun h => unrelated (injury p e (object p e h))

/-- I-II.47.2. The appearance of just redress presupposes that the injury itself is thought unjust. -/
theorem anger_tracks_apparent_injustice
    {P E : Type}
    (angryOver seesJustRedress thinksUnjust : P → E → Prop)
    (p : P)
    (e : E)
    (passion : ∀ x y, angryOver x y → seesJustRedress x y)
    (justice : ∀ x y, seesJustRedress x y → thinksUnjust x y)
    (justTreatment : ¬ thinksUnjust p e) :
    ¬ angryOver p e := fun h => justTreatment (justice p e (passion p e h))

/-- I-II.47.3. An insult at one’s acknowledged excellence can seem especially unjust, whereas vulnerability affords a different route through susceptibility to grief. -/
theorem excellence_and_vulnerability_can_both_favor_anger
    {P : Type}
    (slightAtExcellence vulnerable perceivesInjustice grieves disposedToAnger : P → Prop)
    (x y : P)
    (slight : slightAtExcellence x)
    (weakness : vulnerable y)
    (disproportion : ∀ p, slightAtExcellence p → perceivesInjustice p)
    (injured : ∀ p, vulnerable p → grieves p)
    (appraisal : ∀ p, perceivesInjustice p → disposedToAnger p)
    (affect : ∀ p, grieves p → disposedToAnger p) :
    disposedToAnger x ∧ disposedToAnger y := ⟨appraisal x (disproportion x slight), affect y (injured y weakness)⟩

/-- I-II.47.4. A humble acknowledgment can signal respect and diminish the apparent contempt that provoked anger. -/
theorem acknowledgment_can_mitigate_anger
    {P : Type}
    (acknowledges signalsRespect lessContempt mitigated : P → Prop)
    (p : P)
    (apology : acknowledges p)
    (meaning : ∀ x, acknowledges x → signalsRespect x)
    (contrast : ∀ x, signalsRespect x → lessContempt x)
    (cause : ∀ x, lessContempt x → mitigated x) :
    mitigated p := cause p (contrast p (meaning p apology))

end Aquinas.MoralAngerCauses
