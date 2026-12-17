import Scholasticism.Aquinas.MoralHatred
import Scholasticism.Aquinas.Perfection

namespace Aquinas.OniasAndTheHatredOfApparentEvil

/-- I-II.29.1 arg. 1, ad 1. Apply convertibility from I.5.1 to a
determinate existent. A different predicate, harm to a given recipient,
prevents the inference that everything good as existent suits every recipient. -/
theorem a_real_being_can_be_good_as_actual_and_repugnant_to_one_recipient
    {E P : Type} (thing : E) (recipient : P) (being actual perfect appetible good : E → Prop)
    (fit harms : P → E → Prop) (existsHere : being thing) (harmful : harms recipient thing)
    (esse : ∀ x, being x ↔ actual x) (act : ∀ x, actual x ↔ perfect x)
    (appetite : ∀ x, perfect x ↔ appetible x) (account : ∀ x, appetible x ↔ good x)
    (adverse : ∀ p x, harms p x → ¬ fit p x) :
    (good thing ∧ ¬ fit recipient thing) ∧ ¬ (∀ x, good x → ∀ p, fit p x) := by
  have converted := Aquinas.Prima.convertibility_of_good_and_being E being actual perfect appetible good
    esse act appetite account
  have goodness := (converted thing).mp existsHere
  have unfit := adverse recipient thing harmful
  exact ⟨⟨goodness, unfit⟩, fun universal => unfit (universal thing goodness recipient)⟩

/-- I-II.29.1 arg. 2, co., ad 2. Onias's hatred of genuine wrongdoing
can merit praise while another act of aversion mistakes its object.
For both acts the object is presented under the aspect of evil. -/
theorem the_praise_of_onias_does_not_extend_to_a_hatred_that_mistakes_its_object
    {P G : Type} (onias other : P) (wrong innocent : G)
    (hates repugnant appearsEvil praiseworthy : P → G → Prop) (reallyBad : G → Prop)
    (first : hates onias wrong) (second : hates other innocent)
    (aversion : ∀ p g, hates p g → repugnant p g)
    (appraisal : ∀ p g, repugnant p g → appearsEvil p g)
    (scripture : praiseworthy onias wrong) (innocence : ¬ reallyBad innocent)
    (rightObject : ∀ p g, praiseworthy p g → reallyBad g) :
    (appearsEvil onias wrong ∧ reallyBad wrong) ∧
    (appearsEvil other innocent ∧ ¬ praiseworthy other innocent) ∧
    ¬ (∀ p g, hates p g → praiseworthy p g) := by
  have appearance := Aquinas.MoralHatred.harm_as_object_of_hatred hates repugnant appearsEvil
  have unworthy := fun h => innocence (rightObject other innocent h)
  exact ⟨⟨appearance onias wrong aversion appraisal first, rightObject onias wrong scripture⟩,
    ⟨appearance other innocent aversion appraisal second, unworthy⟩, fun rule => unworthy (rule other innocent second)⟩

/-- I-II.29.1 arg. 3, ad 3. In the source's physical example the
recipient indexes the natural fit of heat. An intellectual or animal
appetite can also disagree with another's appraisal of the same thing. -/
theorem heat_with_different_recipients_and_one_object_with_different_appraisals_allow_opposed_inclinations
    {P G : Type} (fire water first second : P) (heat object : G)
    (fits naturallyRepels seemsGood seemsBad : P → G → Prop)
    (suitsFire : fits fire heat) (againstWater : naturallyRepels water heat)
    (natural : ∀ p g, naturallyRepels p g → ¬ fits p g)
    (one : seemsGood first object) (another : seemsBad second object)
    (sameRespect : ∀ p g, seemsBad p g → ¬ seemsGood p g) :
    (fits fire heat ∧ ¬ fits water heat ∧ fire ≠ water) ∧
    (seemsGood first object ∧ ¬ seemsGood second object ∧ first ≠ second) := by
  have wet := natural water heat againstWater
  have appraisal := sameRespect second object another
  exact ⟨⟨suitsFire, wet, fun h => wet (h ▸ suitsFire)⟩,
    ⟨one, appraisal, fun h => appraisal (h ▸ one)⟩⟩

/-- I-II.29.1 s.c., co. The contrariety of attitudes reaches their
formal objects through the opposition between fitting and repugnant.
The argument here is restricted to the two aspects, leaving neutral or
unconsidered objects outside the division. -/
theorem the_opposite_formal_aspect_of_a_fitting_good_is_repugnance_for_the_same_appetite
    {R : Type} (suitable harmful : R) (contrary : R → R)
    (loveAspect hateAspect : R) (fitting : loveAspect = suitable)
    (opposition : hateAspect = contrary loveAspect)
    (division : contrary suitable = harmful) (different : suitable ≠ harmful) :
    hateAspect = harmful ∧ hateAspect ≠ loveAspect := by
  have aspect := opposition.trans ((congrArg contrary fitting).trans division)
  exact ⟨aspect, fun same => different (fitting.symm.trans (same.symm.trans aspect))⟩

end Aquinas.OniasAndTheHatredOfApparentEvil
