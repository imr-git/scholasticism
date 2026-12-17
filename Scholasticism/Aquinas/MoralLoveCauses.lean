import Scholasticism.Aquinas.MoralLove

namespace Aquinas.MoralLoveCauses

/-- I-II.27.1. The fitting good affects a receptive appetite through the object that pleases it. -/
theorem goodness_is_objective_cause_of_love
    {P G : Type}
    (loves pleasing goodFor objectMoves : P → G → Prop)
    (p : P)
    (g : G)
    (liking : ∀ x y, loves x y → pleasing x y)
    (connatural : ∀ x y, pleasing x y → goodFor x y)
    (reception : ∀ x y, pleasing x y → objectMoves x y)
    (love : loves p g) :
    goodFor p g ∧ objectMoves p g := ⟨connatural p g (liking p g love), reception p g (liking p g love)⟩

/-- I-II.27.2. For sensitive or rational appetite the good moves as apprehended and so elicited love requires cognition. -/
theorem knowledge_required_for_elicited_love
    {P G : Type}
    (loves presented apprehended : P → G → Prop)
    (p : P)
    (g : G)
    (object : ∀ x y, loves x y → presented x y)
    (presentation : ∀ x y, presented x y → apprehended x y)
    (unknown : ¬ apprehended p g) :
    ¬ loves p g := fun h => unknown (presentation p g (object p g h))

/-- I-II.27.3. Two possessors of a common realized form can recognize a unity that grounds goodwill. -/
theorem common_form_disposes_to_benevolence
    {P Form : Type}
    (has : P → Form → Prop)
    (united disposedToGoodwill : P → P → Prop)
    (p q : P)
    (f : Form)
    (actual : has p f ∧ has q f)
    (likeness : ∀ x y z, has x z → has y z → united x y)
    (affection : ∀ x y, united x y → disposedToGoodwill x y) :
    disposedToGoodwill p q := affection p q (likeness p q f actual.1 actual.2)

/-- I-II.27.4. A passion that presupposes a particular love cannot be prior to every love. -/
theorem another_passion_cannot_originate_all_love
    {A : Type}
    (love : A → Prop)
    (prior : A → A → Prop)
    (passion : A)
    (inclination : ∃ x, love x ∧ prior x passion)
    (asymmetry : ∀ x y, prior x y → ¬ prior y x) :
    ¬ (∀ x, love x → prior passion x) := by
  obtain ⟨x, hx, earlier⟩ := inclination
  exact fun first => asymmetry x passion earlier (first x hx)

end Aquinas.MoralLoveCauses
