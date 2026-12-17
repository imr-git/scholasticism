import Scholasticism.Aquinas.TheDesertOfHonorOfficeAndTheEndOfRecognitionDisputed

namespace Aquinas.TheHonorReceivedAndTheGoodItHelpsAnotherAttain

/-- I–II.2.2 ad 1 with II–II.131.1. Even deserved honor referred to God leaves open whether the recipient also seeks the benefit of others or rests in the token itself. -/
theorem the_same_public_honor_can_be_received_with_an_appetite_ordered_to_others_good_or_one_resting_in_the_honor
    {Person Token : Type} (servant selfSeeker : Person) (award : Person → Token)
    (benefit : Person → Bool) (same : award servant = award selfSeeker)
    (otherGood : benefit servant = true) (restsInAward : benefit selfSeeker = false) :
    ¬ ∃ judge : Token → Bool, ∀ p, judge (award p) =
      Aquinas.TheDesertOfHonorOfficeAndTheEndOfRecognitionDisputed.orderedDesireForHonor true true (benefit p) := by
  have cases := Aquinas.TheDesertOfHonorOfficeAndTheEndOfRecognitionDisputed.a_fitting_desire_for_recognition_requires_desert_reference_to_god_and_reference_to_others_good
  rintro ⟨judge, reads⟩
  have benevolent := reads servant
  have selfRegarding := reads selfSeeker
  rw [otherGood, cases.2.2.2] at benevolent
  rw [restsInAward, cases.2.2.1] at selfRegarding
  rw [same] at benevolent
  exact Bool.noConfusion (benevolent.symm.trans selfRegarding)

end Aquinas.TheHonorReceivedAndTheGoodItHelpsAnotherAttain
