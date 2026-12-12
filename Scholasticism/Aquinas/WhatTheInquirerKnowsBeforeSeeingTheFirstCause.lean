import Scholasticism.Aquinas.TheObjectOfVision

namespace Aquinas.WhatTheInquirerKnowsBeforeSeeingTheFirstCause

/-- I–II.3.8 co. Leonine VI p.36 apparatus beta. K states the lack of knowledge of what the cause is even though the inquirer knows that it is. Knowing a further truth as well does not discharge the outstanding inquiry. -/
theorem knowing_another_truth_about_the_first_cause_still_leaves_the_question_of_its_essence
    {P F : Type} (person : P) (existence essence other : F)
    (knows : P → F → Prop) (observes seeks fulfilled : P → Prop)
    (effect : observes person) (cause : ∀ p, observes p → knows p existence)
    (missing : ¬ knows person essence) (another : knows person other) (different : other ≠ existence)
    (wonder : ∀ p, knows p existence → ¬ knows p essence → seeks p)
    (rest : ∀ p, fulfilled p → ¬ seeks p) :
    knows person existence ∧ seeks person ∧ ¬ fulfilled person ∧
      ¬ (∀ f, knows person f → f = existence) := by
  obtain ⟨needs, _⟩ :=
    Aquinas.TheObjectOfVision.inquiry_from_a_created_effect_requires_vision_if_the_inquirer_is_perfectly_happy
      person observes (fun p => knows p existence) (fun p => knows p essence)
      seeks fulfilled effect cause wonder rest
  obtain ⟨want, incomplete⟩ := needs missing
  exact ⟨cause _ effect, want, incomplete, fun sole => different (sole _ another)⟩

/-- I–II.3.7 ad 2. Pa omits primum before principium. If aid in illumination counts as being a principle in a broad sense, God and an angel can both stand in that relation while only God creates the soul. -/
theorem being_a_principle_of_illumination_alone_does_not_distinguish_its_first_source_from_a_minister
    {E F : Type} (god angel : E) (soul : F) (produces creates illuminates : E → F → Prop)
    (production : ∃ x, produces x soul) (mode : ∀ x, produces x soul → creates x soul)
    (first : ∀ x y, creates x y → x = god) (ministry : illuminates angel soul) (distinct : angel ≠ god)
    (source : illuminates god soul) :
    produces god soul ∧ ¬ produces angel soul ∧
      ¬ (∀ x, illuminates x soul → produces x soul) ∧
      ¬ (∀ x y, illuminates x soul → illuminates y soul → x = y) := by
  obtain ⟨origin, service, noCreation⟩ :=
    Aquinas.TheObjectOfVision.angels_can_illuminate_the_soul_without_being_its_creative_origin
      god angel soul produces creates illuminates production mode first ministry distinct
  exact ⟨origin, noCreation, fun all => noCreation (all _ service),
    fun only => distinct (only _ _ service source)⟩

end Aquinas.WhatTheInquirerKnowsBeforeSeeingTheFirstCause
