import Scholasticism.Aquinas.MoralSorrowEffects

namespace Aquinas.MoralSorrowRemedies

/-- The general analogy Aquinas employs in I-II.38.1. Repose in a fitting
good acts on an afflicted appetite as bodily rest acts on fatigue. -/
structure Account (Occasion : Type) where
  pleasant : Occasion → Prop
  repose : Occasion → Prop
  relievesSorrow : Occasion → Prop
  restInGood : ∀ x, pleasant x → repose x
  restAgainstFatigue : ∀ x, repose x → relievesSorrow x

theorem pleasure_as_rest {O : Type} (model : Account O) {x : O}
    (delight : model.pleasant x) : model.relievesSorrow x :=
  model.restAgainstFatigue x (model.restInGood x delight)

/-- I-II.38.2. Tears can be agreeable as an expression fitting the mourner’s disposition. -/
theorem weeping_fits_the_disposition {O : Type} (model : Account O)
    (expressesGrief fitting : O → Prop) {x : O}
    (expression : expressesGrief x)
    (fits : ∀ a, expressesGrief a → fitting a)
    (congruity : ∀ a, fitting a → model.pleasant a) : model.relievesSorrow x :=
  pleasure_as_rest model (congruity x (fits x expression))

/-- I-II.38.3. A grieving friend gives consolation by making the sufferer aware of being loved. -/
theorem friends_grief_signifies_love {O : Type} (model : Account O)
    (friendCondoles perceivesLove : O → Prop) {x : O}
    (sympathy : friendCondoles x)
    (evidence : ∀ a, friendCondoles a → perceivesLove a)
    (beloved : ∀ a, perceivesLove a → model.pleasant a) : model.relievesSorrow x :=
  pleasure_as_rest model (beloved x (evidence x sympathy))

/-- I-II.38.4. Contemplation can delight someone who loves the truth even in tribulation. -/
theorem contemplation_supports_joy {O : Type} (model : Account O)
    (contemplates lovesTruth : O → Prop) {x : O}
    (knowledge : contemplates x)
    (love : lovesTruth x)
    (wisdom : ∀ a, contemplates a → lovesTruth a → model.pleasant a) : model.relievesSorrow x :=
  pleasure_as_rest model (wisdom x knowledge love)

/-- I-II.38.5. A bodily remedy perceived as restoring a suitable state can give delight and so mitigate sorrow. -/
theorem restoration_and_pleasure {O : Type} (model : Account O)
    (restores perceived : O → Prop) {x : O}
    (restored : restores x)
    (known : perceived x)
    (fitting : ∀ a, restores a → perceived a → model.pleasant a) : model.relievesSorrow x :=
  pleasure_as_rest model (fitting x restored known)

end Aquinas.MoralSorrowRemedies
