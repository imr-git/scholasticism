import Scholasticism.Aquinas.MoralDelightValue

namespace Aquinas.MoralSorrow

/-- I-II.35.1. A present evil causes pain only as apprehended by an appetitive subject. -/
theorem pain_requires_apprehended_injury
    {P E : Type}
    (pain perceived presentEvil : P → E → Prop)
    (p : P)
    (e : E)
    (sensation : ∀ x y, pain x y → perceived x y ∧ presentEvil x y)
    (unnoticed : ¬ perceived p e) :
    ¬ pain p e := fun h => unnoticed (sensation p e h).1

/-- I-II.35.2. Pain from an external sensation can occur without the interior apprehension distinctive of sorrow. -/
theorem sorrow_is_a_species_of_pain
    {A : Type}
    (pain interior sorrow : A → Prop)
    (externalSensation : A)
    (kind : ∀ x, sorrow x → pain x ∧ interior x)
    (touch : pain externalSensation)
    (immediate : ¬ interior externalSensation) :
    (∀ x, sorrow x → pain x) ∧ ¬ (∀ x, pain x → sorrow x) := ⟨fun x h => (kind x h).1, fun allSorrow => immediate (kind externalSensation (allSorrow externalSensation touch)).2⟩

/-- I-II.35.3. Present good and present evil specify opposed movements of appetite. -/
theorem pain_and_delight_have_opposed_termini
    {A G : Type}
    (terminus : A → G)
    (opposites : G → G → Prop)
    (contrary : A → A → Prop)
    (pain pleasure : A)
    (good evil : G)
    (lack : terminus pain = evil)
    (possession : terminus pleasure = good)
    (valence : opposites evil good)
    (specification : ∀ x y, opposites (terminus x) (terminus y) → contrary x y) :
    contrary pain pleasure := by
  apply specification
  rw [lack, possession]
  exact valence

/-- I-II.35.4. Sorrow at evil and joy in its opposed good can express the same orientation of appetite. -/
theorem sorrow_and_joy_can_agree_in_direction
    {A G : Type}
    (pursues rejects : A → G → Prop)
    (opposed : G → G → Prop)
    (aligned : A → A → Prop)
    (joy grief : A)
    (good evil : G)
    (repose : pursues joy good)
    (flight : rejects grief evil)
    (opposition : opposed good evil)
    (direction : ∀ x y g e, pursues x g → rejects y e → opposed g e → aligned x y) :
    aligned joy grief := direction joy grief good evil repose flight opposition

/-- I-II.35.5. Contemplation of contraries can exercise the same knowledge, leaving no contrary act of contemplation merely from opposed objects. -/
theorem no_per_se_contrary_to_delight_in_contemplating
    {G K : Type}
    (knowledgeOf : G → K)
    (contrary : K → K → Prop)
    (x y : G)
    (oneScience : knowledgeOf x = knowledgeOf y)
    (separation : ∀ k, ¬ contrary k k) :
    ¬ contrary (knowledgeOf x) (knowledgeOf y) := fun h => separation (knowledgeOf y) (oneScience ▸ h)

/-- I-II.35.6. Flight from the corresponding evil is undertaken for the good whose privation it is. -/
theorem pursuit_of_good_prior_to_avoidance
    {A : Type}
    (forSakeOf primaryTo : A → A → Prop)
    (pursuit flight : A)
    (privation : forSakeOf flight pursuit)
    (perSe : ∀ x y, forSakeOf x y → primaryTo y x)
    (asymmetric : ∀ x y, primaryTo x y → ¬ primaryTo y x) :
    primaryTo pursuit flight ∧ ¬ primaryTo flight pursuit := ⟨perSe flight pursuit privation, asymmetric pursuit flight (perSe flight pursuit privation)⟩

/-- I-II.35.7. Reason or imagination can apprehend every sensible injury plus some evils unavailable to touch. -/
theorem interior_apprehension_wider_than_touch
    {G : Type}
    (touch interior : G → Prop)
    (loss : G)
    (extension : ∀ x, touch x → interior x)
    (imagined : interior loss)
    (invisible : ¬ touch loss) :
    (∀ x, touch x → interior x) ∧ ¬ (∀ x, interior x → touch x) := ⟨extension, fun same => invisible (same loss imagined)⟩

/-- I-II.35.8. Pity concerns an evil of another made one’s own in affection; envy takes another’s good as an evil for oneself. -/
theorem pity_and_envy_apply_sorrow_to_another
    {A G : Type}
    (regardsAsLoss : A → G → Prop)
    (othersEvil othersGood : G → Prop)
    (pity envy : A)
    (injury benefit : G)
    (sympathy : regardsAsLoss pity injury ∧ othersEvil injury)
    (rivalry : regardsAsLoss envy benefit ∧ othersGood benefit)
    (opposition : ∀ g, othersGood g → ¬ othersEvil g) :
    regardsAsLoss pity injury ∧ regardsAsLoss envy benefit ∧ injury ≠ benefit := ⟨sympathy.1, rivalry.1, fun eq => opposition benefit rivalry.2 (eq ▸ sympathy.2)⟩

end Aquinas.MoralSorrow
