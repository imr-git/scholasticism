import Scholasticism.Aquinas.MoralLoveCauses

namespace Aquinas.PleasureHopeAndTheLoveThatComesFirst

/-- I-II.27.4 co. Resolve the division into movement and repose for
each particular passion. Its antecedent love witnesses the failure of
the universal claim that this passion comes before every love. -/
theorem neither_a_movement_nor_a_repose_can_precede_every_love
    {A : Type} (love movement rest : A → Prop) (before : A → A → Prop) (p : A)
    (division : movement p ∨ rest p)
    (motionGround : ∀ a, movement a → ∃ l, love l ∧ before l a)
    (restGround : ∀ a, rest a → ∃ l, love l ∧ before l a)
    (strict : ∀ a b, before a b → ¬ before b a) :
    ∃ l, love l ∧ before l p ∧ ¬ (∀ l', love l' → before p l') := by
  have earlier := division.elim (motionGround p) (restGround p)
  have result := Aquinas.MoralLoveCauses.another_passion_cannot_originate_all_love
    love before p earlier strict
  obtain ⟨l, h, rel⟩ := earlier
  exact ⟨l, h, rel, result⟩

/-- I-II.27.4 arg. 1, ad 1. A pleasant encounter can explain the
subsequent affection while presupposing an earlier good already loved.
The two occurrences of love cannot be the very same token in this order. -/
theorem pleasure_can_mediate_between_two_distinct_occurrences_of_love
    {A : Type} (first pleasure later : A) (love : A → Prop) (before : A → A → Prop)
    (loves : love first ∧ love later) (order : before first pleasure ∧ before pleasure later)
    (trans : ∀ a b c, before a b → before b c → before a c) (irrefl : ∀ a, ¬ before a a) :
    (love first ∧ love later ∧ before first later) ∧ first ≠ later := by
  have earlier := trans first pleasure later order.1 order.2
  exact ⟨⟨loves.1, loves.2, earlier⟩, fun h => irrefl later (h ▸ earlier)⟩

/-- I-II.27.4 arg. 2, ad 2. A desired good can explain a new love for
its provider. A prior love of the good and the acquired affection for
its source have distinct objects in the example. -/
theorem desire_for_money_can_explain_a_new_love_for_its_giver
    {Object : Type} (money giver : Object) (distinct : money ≠ giver)
    (desired lovedFirst lovedLater : Object → Prop) (supplies : Object → Object → Prop)
    (want : desired money) (source : supplies giver money)
    (original : ∀ g, desired g → lovedFirst g)
    (utility : ∀ p g, supplies p g → desired g → lovedLater p) :
    ∃ g p, g ≠ p ∧ lovedFirst g ∧ desired g ∧ lovedLater p := by
  exact ⟨money, giver, distinct, original money want, want, utility giver money source want⟩

/-- I-II.27.4 arg. 3, ad 3. The two proposed routes for hope to
intensify love pass through pleasure or through reinforced desire.
Their common presupposition concerns the very good already loved. -/
theorem either_effect_of_hope_can_strengthen_an_affection_already_present
    {G : Type} (good : G) (hoped alreadyLoved pleases desireStrengthened : G → Prop)
    (initial finalStrength : G → Nat)
    (hope : hoped good) (antecedent : ∀ g, hoped g → alreadyLoved g)
    (via : pleases good ∨ desireStrengthened good)
    (rejoicing : ∀ g, pleases g → initial g < finalStrength g)
    (desiring : ∀ g, desireStrengthened g → initial g < finalStrength g) :
    alreadyLoved good ∧ initial good < finalStrength good ∧ initial good ≠ finalStrength good := by
  have increase := via.elim (rejoicing good) (desiring good)
  exact ⟨antecedent good hope, increase, Nat.ne_of_lt increase⟩

end Aquinas.PleasureHopeAndTheLoveThatComesFirst
