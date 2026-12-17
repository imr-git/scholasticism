import Scholasticism.Aquinas.CharityAndPeace

namespace Aquinas.CharityAndMercy

/-- II-II.30.1, co.. A benefit sought in good faith and an ensuing harm can render suffering contrary to the sufferer’s expectation. -/
theorem unexpected_harm_can_intensify_the_ground_for_compassion
    {P E : Type}
    (expectedGood suffers : P → E → Prop)
    (unexpectedMisfortune : P → E → Prop)
    (sufferer : P)
    (event : E)
    (hope : expectedGood sufferer event)
    (loss : suffers sufferer event)
    (frustration : ∀ p e, expectedGood p e → suffers p e → unexpectedMisfortune p e) :
    ∃ e, suffers sufferer e ∧ unexpectedMisfortune sufferer e := ⟨event, loss, frustration sufferer event hope loss⟩

/-- II-II.30.2, co.. Aquinas distinguishes this route to compassion from the recognition that one might personally suffer a similar loss. -/
theorem union_in_love_can_make_anothers_distress_ones_own
    {P E : Type}
    (united : P → P → Prop)
    (suffers sorrows : P → E → Prop)
    (self friend : P)
    (loss : E)
    (friendship : united self friend)
    (distress : suffers friend loss)
    (fellowFeeling : ∀ p q e, united p q → suffers q e → sorrows p e) :
    sorrows self loss := fellowFeeling self friend loss friendship distress

/-- II-II.30.3, co.. Aquinas’s use of Augustine concerns the rationally ordered act of assisting someone in need, which can satisfy the criterion for a virtuous act. -/
theorem merciful_relief_can_be_governed_by_reason_and_preserve_justice
    {A : Type}
    (relievesNeed preservesJustice regulated virtuous : A → Prop)
    (act : A)
    (assistance : relievesNeed act)
    (just : preservesJustice act)
    (rule : ∀ a, relievesNeed a → preservesJustice a → regulated a)
    (virtue : ∀ a, regulated a → virtuous a) :
    virtuous act := virtue act (rule act assistance just)

/-- II-II.30.4, co.. Among virtues directed to the neighbor mercy can take first place while the human agent’s union with God supplies a higher good under another comparison. -/
theorem the_relation_to_god_and_relief_of_a_neighbor_have_different_priority_scales
    {V : Type}
    (suppliesDefect lesserService : V → Prop)
    (priorInRelief higherForHuman : V → V → Prop)
    (mercy charity service : V)
    (remedy : suppliesDefect mercy)
    (comparisonCase : lesserService service)
    (neighbor : ∀ x y, suppliesDefect x → lesserService y → priorInRelief x y)
    (divineUnion : higherForHuman charity mercy) :
    priorInRelief mercy service ∧ higherForHuman charity mercy := ⟨neighbor mercy service remedy comparisonCase, divineUnion⟩

end Aquinas.CharityAndMercy
