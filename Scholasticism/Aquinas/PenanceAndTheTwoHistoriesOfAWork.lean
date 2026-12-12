import Scholasticism.Aquinas.TertiaRestorationAndParts

namespace Aquinas.PenanceAndTheTwoHistoriesOfAWork

/-- III.89 pr., articles 5–6. A work mortified by a later obstacle and one performed without charity at the outset do not have the same history. Once the present obstacle is removed for both, the original condition still distinguishes them. -/
theorem removing_the_present_obstacle_distinguishes_a_mortified_work_from_one_dead_at_the_outset
    {Work : Type} (mortified dead : Work) (begunInCharity formerObstacle currentObstacle : Work → Prop)
    (firstOrigin : begunInCharity mortified) (interruption : formerObstacle mortified)
    (secondOrigin : ¬ begunInCharity dead)
    (pardon : ¬ currentObstacle mortified ∧ ¬ currentObstacle dead) :
    (¬ Aquinas.Tertia.meritCanBearFruit begunInCharity formerObstacle mortified ∧
      Aquinas.Tertia.meritCanBearFruit begunInCharity currentObstacle mortified) ∧
    (¬ Aquinas.Tertia.meritCanBearFruit begunInCharity currentObstacle dead ∧ mortified ≠ dead) := by
  have restored := Aquinas.Tertia.removing_the_obstacle_restores_an_originally_meritorious_works_capacity_for_its_end
    Work mortified begunInCharity formerObstacle currentObstacle firstOrigin interruption pardon.1
  have original := Aquinas.Tertia.a_work_lacking_charity_at_its_origin_does_not_acquire_that_origin_from_a_later_conversion
    Work dead begunInCharity currentObstacle secondOrigin pardon.2
  exact ⟨restored,original.2,fun e => secondOrigin (e ▸ firstOrigin)⟩

end Aquinas.PenanceAndTheTwoHistoriesOfAWork
