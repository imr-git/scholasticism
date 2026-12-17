import Scholasticism.Aquinas.ConcretePredication
import Scholasticism.Lombard.FractionSacrificeAndMinisterArguments

namespace Aquinas.QualifyingCreatedInTheConfessionOfChrist

/-- III.16.8 co. Compare Lombard IV.13.2's Hosea example. Preserve the
truth of the assertion under the human respect while testing a separate
rule for utterances with a live false reading. The explicit qualification
changes the available readings; it does not change either nature. -/
theorem a_true_human_reading_does_not_license_the_unqualified_creature_formula
    {Formula Respect : Type} (qualified bare : Formula) (human divine : Respect)
    (live : Formula → Respect → Prop) (created : Respect → Prop)
    (allowed : Formula → Prop) (humanity : created human) (deity : ¬ created divine)
    (bothSound : live qualified human ∧ live bare human) (arianReading : live bare divine)
    (restriction : ∀ r, live qualified r → r = human)
    (safe : ∀ f, (∃ r, live f r ∧ created r) → ¬ (∃ r, live f r ∧ ¬ created r) → allowed f)
    (avoid : ∀ f, (∃ r, live f r ∧ ¬ created r) → ¬ allowed f) :
    (allowed qualified ∧ ¬ allowed bare) ∧ created human ∧ ¬ (∀ r, live bare r → created r) := by
  let sound := fun f => ∃ r, live f r ∧ created r
  let risky := fun f => ∃ r, live f r ∧ ¬ created r
  have soundCases : sound qualified ∧ sound bare := ⟨⟨human, bothSound.1, humanity⟩, ⟨human, bothSound.2, humanity⟩⟩
  have noRisk : ¬ risky qualified := by
    rintro ⟨r, available, falseHere⟩
    exact falseHere (restriction r available ▸ humanity)
  have uses := Lombard.a_name_with_a_sound_marital_sense_can_still_be_unsuitable_in_worship_because_it_can_recall_an_idol
    qualified bare sound risky allowed soundCases ⟨noRisk, divine, arianReading, deity⟩ safe avoid
  have respects := Aquinas.ConcretePredication.qualification_removes_a_false_reading
    human divine (live bare) created arianReading humanity deity
  exact ⟨uses.1, respects⟩

end Aquinas.QualifyingCreatedInTheConfessionOfChrist
