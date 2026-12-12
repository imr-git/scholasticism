import Scholasticism.Aquinas.OrdinaryVirtueAndReadinessForGreatExpenditure
import Scholasticism.Aquinas.HabitActAndTheLossOfAnInfusedVirtue
import Scholasticism.Aquinas.ExecutionConsequencesAndMoralUnity

namespace Aquinas.RepeatedPracticeAndTheLossForeseenOnTheWay

/-- I-II.73.1 ad 2. Aquinas gives separate premises for one act, an acquired contrary habit, and the dependence of perfect moral virtue on prudence. -/
theorem repeated_contrary_practice_can_remove_prudence_while_a_local_good_inclination_survives
    {V : Type} (singleForms singleDestroys requiredEnd localGood perfect : V → Prop)
    (impaired retained : V) (contraryHabit prudent : Prop)
    (practice : ¬ singleForms impaired) (symmetry : ∀ v, singleDestroys v → singleForms v)
    (newHabit : contraryHabit) (loss : contraryHabit → ¬ requiredEnd impaired)
    (inclination : localGood retained) (principles : prudent → ∀ v, requiredEnd v)
    (formal : ∀ v, perfect v → prudent) :
    ¬ singleDestroys impaired ∧ localGood retained ∧ ¬ prudent ∧ ∀ v, ¬ perfect v := by
  have one := HabitActAndTheLossOfAnInfusedVirtue.the_analogy_between_generation_and_destruction_by_contrary_practices_excludes_the_loss_of_an_acquired_virtue_by_one_act
    impaired singleForms singleDestroys practice symmetry
  have connected := OrdinaryVirtueAndReadinessForGreatExpenditure.disorder_in_one_end_leaves_room_for_local_self_control_but_excludes_perfect_virtue
    localGood requiredEnd perfect prudent retained impaired inclination (loss newHabit) principles formal
  exact ⟨one, connected⟩

/-- I-II.73.8 co. A traveler pursues an end, sees that taking the route will harm the crop, and accepts that cost. The earlier treatment of foreseen consequences distinguishes the basis of the imputation from direct intention. -/
theorem the_travelers_foreseen_damage_can_count_indirectly_even_when_harming_the_crop_is_outside_the_aim
    {E : Type} (crop usual accident : E) (foreseen ordinary incidental counts intended : E → Prop)
    (warning : foreseen crop) (otherAim : ¬ intended crop)
    (normal : ¬ foreseen usual ∧ ordinary usual) (exceptional : ¬ foreseen accident ∧ incidental accident)
    (kinds : ∀ x, incidental x → ¬ ordinary x) (accepted : ∀ x, foreseen x → counts x)
    (belongs : ∀ x, ordinary x → counts x) (limits : ∀ x, counts x → foreseen x ∨ ordinary x) :
    (counts crop ∧ ¬ intended crop) ∧ (counts usual ∧ ¬ counts accident) ∧
    ¬ (∀ x, counts x → intended x) := by
  have outcomes := ExecutionConsequencesAndMoralUnity.foreseeing_a_consequence_and_its_flowing_from_the_kind_of_deed_suffice_in_different_cases
    crop usual accident foreseen ordinary incidental counts warning normal exceptional kinds accepted belongs limits
  exact ⟨⟨outcomes.1.1, otherAim⟩, outcomes.1.2, fun all => otherAim (all crop outcomes.1.1)⟩

end Aquinas.RepeatedPracticeAndTheLossForeseenOnTheWay
