import Scholasticism.Aquinas.MoralImputation

namespace Aquinas.MoralPassivity

/-- I-II.22.1. A reception involving loss of a prior condition requires bodily change and so belongs to the soul through the composite. -/
theorem proper_passion_belongs_to_the_composite
    {A : Type}
    (receives loses bodilyChange compositeAffected : A → Prop)
    (x : A)
    (passion : receives x ∧ loses x)
    (change : ∀ a, receives a → loses a → bodilyChange a)
    (subject : ∀ a, bodilyChange a → compositeAffected a) :
    bodilyChange x ∧ compositeAffected x := by
  have h := change x passion.1 passion.2
  exact ⟨h, subject x h⟩

/-- I-II.22.2. Knowledge receives a likeness while appetite tends to the thing itself, the direction characteristic of passion. -/
theorem appetite_is_drawn_to_the_thing_itself
    {F G : Type}
    (approaches holdsLikeness : F → G → Prop)
    (showsPassivity : F → Prop)
    (appetite knowledge : F)
    (thing : G)
    (desire : approaches appetite thing)
    (cognition : holdsLikeness knowledge thing)
    (attraction : ∀ f g, approaches f g → showsPassivity f) :
    showsPassivity appetite ∧ holdsLikeness knowledge thing := ⟨attraction appetite thing desire, cognition⟩

/-- I-II.22.3. Sensitive appetite is organic, whereas intellectual appetite as such does not require bodily change. -/
theorem proper_passion_requires_an_organic_change
    {F : Type}
    (organChangeRequired properPassion : F → Prop)
    (will sensitive : F)
    (intellectual : ¬ organChangeRequired will)
    (sensory : organChangeRequired sensitive)
    (alteration : ∀ f, properPassion f → organChangeRequired f) :
    organChangeRequired sensitive ∧ ¬ properPassion will := ⟨sensory, fun h => intellectual (alteration will h)⟩

end Aquinas.MoralPassivity
