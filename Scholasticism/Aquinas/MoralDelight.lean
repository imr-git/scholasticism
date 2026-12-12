import Scholasticism.Aquinas.MoralDesire

namespace Aquinas.MoralDelight

/-- I-II.31.1. Perceiving attainment of a fitting good gives rise to a sensitive appetitive movement. -/
theorem sensible_perception_of_attainment
    {A : Type}
    (perceivesAttainment sensoryMotion properlyPassion : A → Prop)
    (x : A)
    (satisfaction : perceivesAttainment x)
    (affect : ∀ a, perceivesAttainment a → sensoryMotion a)
    (kind : ∀ a, sensoryMotion a → properlyPassion a) :
    properlyPassion x := kind x (affect x satisfaction)

/-- I-II.31.2. The attained good is the terminus of motion, so delight considered precisely as this attainment includes no succession. -/
theorem delight_at_a_terminus_is_not_successive_in_itself
    {A : Type}
    (atTerm involvesSuccession intrinsicallyTemporal : A → Prop)
    (x : A)
    (attained : atTerm x)
    (complete : ∀ a, atTerm a → ¬ involvesSuccession a)
    (time : ∀ a, intrinsicallyTemporal a → involvesSuccession a) :
    ¬ intrinsicallyTemporal x := fun h => complete x attained (time x h)

/-- I-II.31.3. The distinction between sensitive pleasure and joy following reason yields a case of pleasure without joy. -/
theorem pleasure_is_wider_than_joy
    {P : Type}
    (pleasures rationalApproves rejoices : P → Prop)
    (animal : P)
    (sense : pleasures animal)
    (nonrational : ¬ rationalApproves animal)
    (criterion : ∀ x, rejoices x → rationalApproves x) :
    ¬ (∀ x, pleasures x → rejoices x) := fun h => nonrational (criterion animal (h animal sense))

/-- I-II.31.4. Rational apprehension can move the will into repose without the organic change of bodily pleasure. -/
theorem joy_in_intellectual_appetite
    {A : Type}
    (rationallyKnown willAtRest joy bodilyPleasure requiresOrgan : A → Prop)
    (a : A)
    (intellectual : rationallyKnown a ∧ willAtRest a)
    (rationalJoy : ∀ x, rationallyKnown x → willAtRest x → joy x)
    (immaterial : ¬ requiresOrgan a)
    (sense : ∀ x, bodilyPleasure x → requiresOrgan x) :
    joy a ∧ ¬ bodilyPleasure a := ⟨rationalJoy a intellectual.1 intellectual.2, fun h => immaterial (sense a h)⟩

/-- I-II.31.5. Intellectual cognition is a greater perfection and its operation is more fully known through reflection. -/
theorem intellectual_delight_in_its_own_operation
    {F : Type}
    (greaterPerfection moreReflective greaterDelight : F → F → Prop)
    (understanding sensation : F)
    (perfection : greaterPerfection understanding sensation)
    (reflexive : moreReflective understanding sensation)
    (knownGood : ∀ x y, greaterPerfection x y → moreReflective x y → greaterDelight x y) :
    ∃ f, greaterPerfection f sensation ∧ greaterDelight f sensation := ⟨understanding, perfection, knownGood understanding sensation perfection reflexive⟩

/-- I-II.31.6. The ranking of the senses varies with the good of knowledge and the utility of bodily conservation. -/
theorem sight_and_touch_under_distinct_aspects
    {F R : Type}
    (preferred : R → F → F → Prop)
    (sight touch : F)
    (knowledge survival : R)
    (cognition : preferred knowledge sight touch)
    (utility : preferred survival touch sight)
    (strict : ∀ r x y, preferred r x y → ¬ preferred r y x) :
    knowledge ≠ survival := fun eq => strict knowledge sight touch cognition (eq ▸ utility)

/-- I-II.31.7. A damaged disposition can make something welcome to an individual despite its departure from the species norm. -/
theorem individual_disposition_and_species_norm
    {P G : Type}
    (speciesFitting : G → Prop)
    (individuallyFitting pleases : P → G → Prop)
    (fevered : P)
    (g : G)
    (condition : individuallyFitting fevered g)
    (exception : ¬ speciesFitting g)
    (response : ∀ p x, individuallyFitting p x → pleases p x) :
    pleases fevered g ∧ ¬ speciesFitting g := ⟨response fevered g condition, exception⟩

/-- I-II.31.8. Two reposes of appetite can be opposed through the termini in which the person takes pleasure. -/
theorem contrary_delights_from_contrary_ends
    {A G : Type}
    (rests : A → G)
    (opposedEnds : G → G → Prop)
    (contrary : A → A → Prop)
    (p q : A)
    (x y : G)
    (first : rests p = x)
    (second : rests q = y)
    (opposition : opposedEnds x y)
    (repose : ∀ a b, opposedEnds (rests a) (rests b) → contrary a b) :
    contrary p q := by
  apply repose
  rw [first, second]
  exact opposition

end Aquinas.MoralDelight
