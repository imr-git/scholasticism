import Scholasticism.Lombard.FirstEvilAndPrivationArguments
import Scholasticism.Aquinas.TheWatchmansObligationAndTheReferentsOfAPropheticJudgment

namespace Aquinas.TheWisePersonAugustineComparesWithGod

/-- I-II.79.3, arg. 1. In Eighty-three Questions 3 Augustine reasons from a wise agent to the divine will and seeks a different author for the wrong. The Master quotes the conclusion in II.35. Aquinas distinguishes the hardening that consists in the culpable turn from the subsequent judicial withdrawal of aid. -/
theorem augustines_argument_from_a_wise_agent_excludes_authorship_of_the_fault_in_hardening_without_excluding_a_judgment_upon_it
    {A : Type}
    (wise god : A)
    (introducesDecline willsDecline capableOfFault withholdsInJudgment : A → Prop)
    (atLeastAsFreeOfFault : A → A → Prop)
    (wiseCharacter : ¬ capableOfFault wise)
    (superior : atLeastAsFreeOfFault god wise)
    (bound : ∀ x y, atLeastAsFreeOfFault x y → capableOfFault x → capableOfFault y)
    (culpableAuthor : ∀ x, introducesDecline x → capableOfFault x)
    (byWill : ∀ x, introducesDecline x ↔ willsDecline x)
    (faultHasOwner : ∃ x, willsDecline x)
    (judgment : withholdsInJudgment god) :
    (¬ introducesDecline god ∧ (∃ x, x ≠ god ∧ willsDecline x)) ∧ (withholdsInJudgment god ∧ ¬ willsDecline god) ∧ ¬ (∀ x, withholdsInJudgment x → introducesDecline x) := by
  have h := Lombard.augustines_comparison_with_a_wise_person_rules_out_attributing_the_fault_that_worsens_a_person_to_the_divine_will wise god introducesDecline willsDecline capableOfFault atLeastAsFreeOfFault wiseCharacter superior bound culpableAuthor byWill faultHasOwner
  exact ⟨⟨h.1.2,h.2.2⟩,⟨judgment,h.2.1⟩,fun all => h.1.2 (all _ judgment)⟩

end Aquinas.TheWisePersonAugustineComparesWithGod
