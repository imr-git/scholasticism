import Scholasticism.Aquinas.MoralCounsel

namespace Aquinas.MoralConsent

/-- I-II.15.1. Consent applies appetite to the thing itself through complacency in it. -/
theorem consent_as_appetitive_adherence
    {A G : Type}
    (consent appetitive : A → Prop)
    (adheres approves : A → G → Prop)
    (act : A)
    (application : ∀ a, consent a → ∃ g, adheres a g ∧ approves a g)
    (appetite : ∀ a g, adheres a g → approves a g → appetitive a)
    (h : consent act) :
    ∃ g, adheres act g ∧ appetitive act := by
  obtain ⟨g, applied, pleased⟩ := application act h
  exact ⟨g, applied, appetite act g applied pleased⟩

/-- I-II.15.2. Applying an appetitive motion requires control over that motion, which instinctive appetite lacks. -/
theorem instinctive_appetite_is_not_consent
    {P : Type}
    (beast appetites applies controls consents : P → Prop)
    (b : P)
    (animal : beast b)
    (instinct : ∀ x, beast x → appetites x ∧ ¬ controls x)
    (application : ∀ x, consents x → applies x)
    (master : ∀ x, applies x → controls x) :
    appetites b ∧ ¬ consents b := ⟨(instinct b animal).1, fun h => (instinct b animal).2 (master b (application b h))⟩

/-- I-II.15.3. Application of appetite to a determination of counsel presupposes an object deliberated as a means. -/
theorem consent_follows_counsel_about_means
    {G : Type}
    (consented determinedByCounsel means ultimate : G → Prop)
    (g : G)
    (assent : ∀ x, consented x → determinedByCounsel x)
    (counsel : ∀ x, determinedByCounsel x → means x)
    (unused : ∀ x, ultimate x → ¬ means x)
    (last : ultimate g) :
    ¬ consented g := fun h => unused g last (counsel g (assent g h))

/-- I-II.15.4. A verdict open to revision by divine reasons is not the final assent to action. -/
theorem final_consent_requires_higher_reason
    {A : Type}
    (finalConsent finalVerdict divineReviewOpen : A → Prop)
    (a : A)
    (consent : ∀ x, finalConsent x → finalVerdict x)
    (hierarchy : ∀ x, divineReviewOpen x → ¬ finalVerdict x)
    (review : divineReviewOpen a) :
    ¬ finalConsent a := fun h => hierarchy a review (consent a h)

end Aquinas.MoralConsent
