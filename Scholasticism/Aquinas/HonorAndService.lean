import Scholasticism.Aquinas.ObservanceAndOffice

namespace Aquinas.HonorAndService

/-- II-II.103.1, co.. Interior acknowledgment suffices before the knower of hearts, while testimony to human beings needs an expressive medium. -/
theorem honor_intended_as_human_testimony_needs_an_outward_sign
    {A : Type}
    (publicHonor mustBeManifested requiresOutwardSign : A → Prop)
    (honor : A)
    (publicAct : publicHonor honor)
    (testimony : ∀ a, publicHonor a → mustBeManifested a)
    (expression : ∀ a, mustBeManifested a → requiresOutwardSign a) :
    requiresOutwardSign honor := expression honor (testimony honor publicAct)

/-- II-II.103.2, co.. Aquinas permits an honor grounded in one respect of excellence even where its recipient lacks overall superiority. -/
theorem honor_for_a_particular_excellence_need_not_imply_superiority_in_every_respect
    {P : Type}
    (excelsInOneRespect meritsHonor superiorOverall : P → Prop)
    (neighbor : P)
    (localExcellence : excelsInOneRespect neighbor)
    (ground : ∀ p, excelsInOneRespect p → meritsHonor p)
    (limit : ¬ superiorOverall neighbor) :
    ¬ (∀ p, meritsHonor p → superiorOverall p) := fun h => limit (h neighbor (ground neighbor localExcellence))

/-- II-II.103.3, co.. The different grounds of divine worship and human service distinguish latria from dulia in Aquinas’s account. -/
theorem full_and_participated_dominion_assign_distinct_kinds_of_service
    {A R : Type}
    (groundOfService : A → R)
    (latria dulia : A)
    (full participated : R)
    (divine : groundOfService latria = full)
    (human : groundOfService dulia = participated)
    (limited : full ≠ participated) :
    latria ≠ dulia := fun h => limited (divine.symm.trans ((congrArg groundOfService h).trans human))

/-- II-II.103.4, co.. The broad use of dulia covers kinds of honor outside the servant’s reverence for a master. -/
theorem broad_human_reverence_extends_beyond_the_strict_use_of_dulia
    {A : Type}
    (broadDulia strictDulia honorsTeacher : A → Prop)
    (act : A)
    (teaching : honorsTeacher act)
    (wider : ∀ a, honorsTeacher a → broadDulia a)
    (narrower : ¬ strictDulia act) :
    ¬ (∀ a, broadDulia a → strictDulia a) := fun h => narrower (h act (wider act teaching))

end Aquinas.HonorAndService
