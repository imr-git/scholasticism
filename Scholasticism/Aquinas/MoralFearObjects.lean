import Scholasticism.Aquinas.MoralFear

namespace Aquinas.MoralFearObjects

/-- I-II.42.1. The good enters fear as what the directly feared evil would take away. -/
theorem fear_of_losing_a_loved_good
    {P G E : Type}
    (fears : P → E → Prop)
    (loves : P → G → Prop)
    (deprives : E → G → Prop)
    (endangered : P → G → Prop)
    (p : P)
    (harm : E)
    (g : G)
    (evil : fears p harm)
    (dear : loves p g)
    (loss : deprives harm g)
    (threat : ∀ x e y, fears x e → deprives e y → endangered x y) :
    loves p g ∧ endangered p g := ⟨dear, threat p harm g evil loss⟩

/-- I-II.42.2. Knowing one will die does not supply immediate fear if death is not imagined as an approaching evil. -/
theorem natural_death_when_it_seems_remote
    {P : Type}
    (knowsDeath imaginesNear fearsDeath : P → Prop)
    (p : P)
    (knowledge : knowsDeath p)
    (distant : ¬ imaginesNear p)
    (imagination : ∀ x, fearsDeath x → imaginesNear x) :
    knowsDeath p ∧ ¬ fearsDeath p := ⟨knowledge, fun h => distant (imagination p h)⟩

/-- I-II.42.3. Fault in its voluntary aspect is under the agent’s control, while fear concerns what cannot readily be averted. -/
theorem fault_as_voluntary_is_not_feared_as_external
    {E : Type}
    (entirelyVoluntary easilyAvoided feared : E → Prop)
    (fault : E)
    (will : entirelyVoluntary fault)
    (control : ∀ x, entirelyVoluntary x → easilyAvoided x)
    (hard : ∀ x, feared x → ¬ easilyAvoided x) :
    ¬ feared fault := fun h => hard fault h (control fault will)

/-- I-II.42.4. An impending occasion of unavoidable fear may be feared even where voluntary regulation of a passion is possible. -/
theorem fear_can_itself_be_feared_under_exterior_aspect
    {E : Type}
    (uncontrolledImminent requiresResistance feared : E → Prop)
    (occasion : E)
    (event : uncontrolledImminent occasion)
    (danger : ∀ x, uncontrolledImminent x → requiresResistance x)
    (anticipated : ∀ x, requiresResistance x → feared x) :
    ∃ e, uncontrolledImminent e ∧ feared e := ⟨occasion, event, anticipated occasion (danger occasion event)⟩

/-- I-II.42.5. An unanticipated threat is harder to resist insofar as it removes the opportunity to prepare remedies. -/
theorem surprise_removes_time_to_prepare
    {E : Type}
    (sudden prepared readilyResisted : E → Prop)
    (e : E)
    (surprise : sudden e)
    (preparation : ∀ x, sudden x → ¬ prepared x)
    (needsRemedy : ∀ x, readilyResisted x → prepared x) :
    ¬ readilyResisted e := fun r => preparation e surprise (needsRemedy e r)

/-- I-II.42.6. When an evil is taken to be lasting, its duration increases perceived harm and so fear. -/
theorem irremediability_increases_fear_by_duration
    {E : Type}
    (irremediable lasting graver moreFeared : E → Prop)
    (e : E)
    (noRemedy : irremediable e)
    (duration : ∀ x, irremediable x → lasting x)
    (quantity : ∀ x, lasting x → graver x)
    (object : ∀ x, graver x → moreFeared x) :
    moreFeared e := object e (quantity e (duration e noRemedy))

end Aquinas.MoralFearObjects
