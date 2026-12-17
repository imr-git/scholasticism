import Scholasticism.Aquinas.StagesAndLossOfCharityDisputed
import Scholasticism.Lombard.PerseveranceAndDivineLoveArguments

namespace Aquinas.EarlierCharityItsIntentionAndItsFinalFruitDisputed

/-- II-II.24.11 ad 2, with Sent. III.31 c.1 §8. The changed choice in this
case goes against the earlier purpose. A separate premise specifies the
disciple's final condition, as in Lombard's example. -/
theorem a_case_of_charity_lost_by_changed_choice_can_lack_final_fruit_without_an_initial_plan_to_cease
    {Person : Type} (disciple : Person)
    (justThen hadCharity perseveres finallyGood attainedBeatitude : Person → Prop)
    (intendedContinuance intendedCessation laterChoseAgainst laterCeased : Person → Prop)
    (earlierJustice : justThen disciple)
    (possession : ∀ p, justThen p → hadCharity p)
    (endState : ¬ finallyGood disciple)
    (completion : ∀ p, perseveres p → finallyGood p)
    (fruit : ∀ p, attainedBeatitude p → finallyGood p)
    (charitysPurpose : ∀ p, hadCharity p → intendedContinuance p)
    (contraryIntentions : ∀ p, intendedContinuance p → ¬ intendedCessation p)
    (changedChoice : laterChoseAgainst disciple)
    (effectOfChange : ∀ p, laterChoseAgainst p → laterCeased p) :
    ((hadCharity disciple ∧ ¬ attainedBeatitude disciple) ∧
      laterCeased disciple ∧ ¬ intendedCessation disciple) ∧
    ¬ (∀ p, laterCeased p → intendedCessation p) := by
  have earlier := Lombard.once_possessed_charity_can_be_real_without_bringing_its_possessor_to_beatitude
    disciple justThen hadCharity perseveres finallyGood attainedBeatitude
    earlierJustice possession endState completion fruit
  have original := charitysPurpose disciple earlier.1.1
  have loss := effectOfChange disciple changedChoice
  constructor
  · exact ⟨earlier.1, loss, contraryIntentions disciple original⟩
  · exact Aquinas.StagesAndLossOfCharityDisputed.a_later_failure_can_contradict_an_original_intention_without_being_part_of_that_original_intention
      intendedContinuance laterCeased intendedCessation disciple original contraryIntentions loss

end Aquinas.EarlierCharityItsIntentionAndItsFinalFruitDisputed
