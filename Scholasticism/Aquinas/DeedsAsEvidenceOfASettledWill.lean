import Scholasticism.Aquinas.ExecutionConsequencesAndMoralUnity

namespace Aquinas.DeedsAsEvidenceOfASettledWill

/-- I–II.20.4 arg. 1, with Pseudo-Chrysostom, Opus imperfectum in Matthaeum XLVI on Matthew 23:34 and Romans 2:15–16. Equal public evidence in two cases cannot determine their different settled wills. If the deeds in these cases disclose those wills, public evidence can then discriminate them. Direct knowledge of the heart can do so throughout. -/
theorem a_deed_can_reveal_a_difference_of_will_to_witnesses_whose_earlier_evidence_was_the_same {Case Purpose Sign : Type}
    (a b : Case)
    (will divineReads : Case → Purpose)
    (before after : Case → Sign)
    (decodes : Sign → Purpose)
    (hidden : before a = before b)
    (purposes : will a ≠ will b)
    (knows : ∀ x, divineReads x = will x)
    (disclosureA : decodes (after a) = will a)
    (disclosureB : decodes (after b) = will b) :
    (divineReads a ≠ divineReads b ∧ after a ≠ after b) ∧ ¬ (∃ readSign : Sign → Purpose, ∀ x, readSign (before x) = will x) := by
  have divine : divineReads a ≠ divineReads b := fun eq => purposes ((knows a).symm.trans (eq.trans (knows b)))
  have visible : after a ≠ after b := fun eq => purposes (disclosureA.symm.trans ((congrArg decodes eq).trans disclosureB))
  refine ⟨⟨divine,visible⟩,?_⟩
  rintro ⟨readSign,h⟩
  exact purposes ((h a).symm.trans ((congrArg readSign hidden).trans (h b)))

end Aquinas.DeedsAsEvidenceOfASettledWill
