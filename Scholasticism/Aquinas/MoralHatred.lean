import Scholasticism.Aquinas.MoralLoveEffects

namespace Aquinas.MoralHatred

/-- I-II.29.1. Hatred arises from aversion to what appears contrary and so regards its object under an aspect of evil. -/
theorem harm_as_object_of_hatred
    {P G : Type}
    (hates repugnant appearsEvil : P → G → Prop)
    (p : P)
    (g : G)
    (aversion : ∀ x y, hates x y → repugnant x y)
    (contrary : ∀ x y, repugnant x y → appearsEvil x y)
    (h : hates p g) :
    appearsEvil p g := contrary p g (aversion p g h)

/-- I-II.29.2. What repels the agent does so as obstructing or corrupting a fitting good. -/
theorem hatred_presupposes_a_loved_good
    {P G : Type}
    (hates loves fitting : P → G → Prop)
    (obstructs : G → G → Prop)
    (p : P)
    (bad : G)
    (repels : ∀ x y, hates x y → ∃ z, obstructs y z ∧ fitting x z)
    (affection : ∀ x z, fitting x z → loves x z)
    (injury : hates p bad) :
    ∃ g, loves p g ∧ obstructs bad g := by
  obtain ⟨g, blocked, fit⟩ := repels p bad injury
  exact ⟨g, affection p g fit, blocked⟩

/-- I-II.29.3. A hatred is measured against its corresponding causal love, not against an unrelated lesser love. -/
theorem hatred_cannot_exceed_its_own_causal_love
    {A : Type}
    (hatred love : A → Prop)
    (causes stronger : A → A → Prop)
    (h : A)
    (origin : ∀ a, hatred a → ∃ l, love l ∧ causes l a)
    (efficacy : ∀ a e, causes a e → ¬ stronger e a)
    (actual : hatred h) :
    ∃ l, love l ∧ ¬ stronger h l := by
  obtain ⟨l, beloved, cause⟩ := origin h actual
  exact ⟨l, beloved, efficacy l h cause⟩

/-- I-II.29.4. What appears good for oneself may in reality harm oneself, allowing incidental self-hatred. -/
theorem apparent_good_and_accidental_self_harm
    {P G : Type}
    (seeks seemsGood : P → G → Prop)
    (harmful incidentallyHarmsSelf : P → G → Prop)
    (p : P)
    (g : G)
    (choice : seeks p g)
    (will : ∀ x y, seeks x y → seemsGood x y)
    (harm : harmful p g)
    (result : ∀ x y, seeks x y → harmful x y → incidentallyHarmsSelf x y) :
    seemsGood p g ∧ incidentallyHarmsSelf p g := ⟨will p g choice, result p g choice harm⟩

/-- I-II.29.5. A particular true disclosure can oppose a loved good and be hated under that aspect. -/
theorem particular_truth_can_be_repugnant
    {P T : Type}
    (trueClaim : T → Prop)
    (obstructsLovedGood repels : P → T → Prop)
    (p : P)
    (t : T)
    (truth : trueClaim t)
    (contrast : obstructsLovedGood p t)
    (repugnance : ∀ x y, obstructsLovedGood x y → repels x y) :
    ∃ x, trueClaim x ∧ repels p x := ⟨t, truth, repugnance p t contrast⟩

/-- I-II.29.6. The sheep can recoil from each particular wolf under its perceived natural character. -/
theorem aversion_to_a_kind_without_concept_of_universality
    {Animal : Type}
    (wolf : Animal → Prop)
    (perceivesThreat avoids : Animal → Animal → Prop)
    (sheep : Animal)
    (estimation : ∀ w, wolf w → perceivesThreat sheep w)
    (aversion : ∀ x y, perceivesThreat x y → avoids x y) :
    ∀ w, wolf w → avoids sheep w := fun w h => aversion sheep w (estimation w h)

end Aquinas.MoralHatred
