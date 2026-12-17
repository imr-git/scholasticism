import Scholasticism.Aquinas.TertiaRemission

namespace Aquinas.Tertia

/-- A once-meritorious work can reach its end when the obstacle in the agent has been removed. -/
def meritCanBearFruit {Work : Type} (formerlyInCharity presentObstacle : Work → Prop)
    (work : Work) : Prop := formerlyInCharity work ∧ ¬ presentObstacle work

/-- ST III.89.1. The common root of the virtues. -/
theorem the_common_root_of_infused_virtues_explains_why_they_are_restored_together
    (E F : Type)
    (person : E)
    (restoredByPenance grace : E → Prop)
    (infusedVirtue : F → Prop)
    (possesses : E → F → Prop)
    (restoration : restoredByPenance person)
    (pardon : ∀ x, restoredByPenance x → grace x)
    (commonRoot : ∀ x v, grace x → infusedVirtue v → possesses x v)
    : ∀ v, infusedVirtue v → possesses person v := fun v hv => commonRoot person v (pardon person restoration) hv

/-- ST III.89.2. The degree of restoration. -/
theorem the_degree_of_restored_grace_need_not_be_the_former_degree
    (oldDegree newDegree : Nat)
    (newDisposition : oldDegree < newDegree)
    : newDegree ≠ oldDegree := Ne.symm (Nat.ne_of_lt newDisposition)

/-- ST III.89.3. Restoration of dignity and the history of innocence. -/
theorem recovered_filial_dignity_is_compatible_with_the_permanent_loss_of_never_having_fallen
    (E : Type)
    (penitent : E)
    (reconciled countedAsChild previouslyFell neverFell : E → Prop)
    (pardon : reconciled penitent)
    (adoption : ∀ x, reconciled x → countedAsChild x)
    (history : previouslyFell penitent)
    (innocence : ∀ x, neverFell x → ¬ previouslyFell x)
    : countedAsChild penitent ∧ ¬ neverFell penitent := ⟨adoption penitent pardon, fun h => innocence penitent h history⟩

/-- ST III.89.4. The death of a once living work. -/
theorem a_subsequent_obstacle_can_suspend_the_fruit_of_a_previously_meritorious_act
    (E : Type)
    (work : E)
    (formerlyInCharity presentObstacle : E → Prop)
    (onceLiving : formerlyInCharity work)
    (graveFault : presentObstacle work)
    : formerlyInCharity work ∧ ¬ meritCanBearFruit formerlyInCharity presentObstacle work := ⟨onceLiving, fun h => h.2 graveFault⟩

/-- ST III.89.5. Revival after justification. -/
theorem removing_the_obstacle_restores_an_originally_meritorious_works_capacity_for_its_end
    (E : Type)
    (work : E)
    (formerlyInCharity earlierObstacle laterObstacle : E → Prop)
    (original : formerlyInCharity work)
    (interruption : earlierObstacle work)
    (restoredGrace : ¬ laterObstacle work)
    : ¬ meritCanBearFruit formerlyInCharity earlierObstacle work ∧ meritCanBearFruit formerlyInCharity laterObstacle work := ⟨fun h => h.2 interruption, original, restoredGrace⟩

/-- ST III.89.6. A work dead from its beginning. -/
theorem a_work_lacking_charity_at_its_origin_does_not_acquire_that_origin_from_a_later_conversion
    (E : Type)
    (work : E)
    (formerlyInCharity presentObstacle : E → Prop)
    (origin : ¬ formerlyInCharity work)
    (laterPardon : ¬ presentObstacle work)
    : ¬ presentObstacle work ∧ ¬ meritCanBearFruit formerlyInCharity presentObstacle work := ⟨laterPardon, fun h => origin h.1⟩

/-- ST III.90.1. How one sacrament admits parts. -/
theorem several_actions_on_the_side_of_the_penitent_can_make_up_the_matter_of_one_sacrament
    (E : Type)
    (contrition confession : E)
    (neededForIntegralMatter : E → Prop)
    (first : neededForIntegralMatter contrition)
    (second : neededForIntegralMatter confession)
    (distinctActions : contrition ≠ confession)
    : ∃ x y, neededForIntegralMatter x ∧ neededForIntegralMatter y ∧ x ≠ y := ⟨contrition, confession, first, second, distinctActions⟩

/-- ST III.90.2. Contrition, confession and satisfaction. -/
theorem reconciliation_joins_the_will_to_repair_submission_to_judgment_and_the_execution_of_repair
    (E : Type)
    (contrition confession satisfaction : E)
    (purposesReparation submitsToJudgment carriesOutDetermination : E → Prop)
    (intention : purposesReparation contrition)
    (submission : submitsToJudgment confession)
    (performance : carriesOutDetermination satisfaction)
    : ∃ x y z, purposesReparation x ∧ submitsToJudgment y ∧ carriesOutDetermination z := ⟨contrition, confession, satisfaction, intention, submission, performance⟩

/-- ST III.90.3. Integral parts and classification by species. -/
theorem no_single_integral_part_satisfies_the_conjunction_required_of_complete_penance
    (E : Type)
    (contritionAlone : E)
    (hasContrition hasConfession hasSatisfaction : E → Prop)
    (first : hasContrition contritionAlone)
    (missing : ¬ hasConfession contritionAlone)
    : hasContrition contritionAlone ∧ ¬ (hasContrition contritionAlone ∧ hasConfession contritionAlone ∧ hasSatisfaction contritionAlone) := ⟨first, fun h => missing h.2.1⟩

/-- ST III.90.4. Three changes sought by the virtue. -/
theorem different_ends_can_distinguish_the_kinds_of_penitential_change
    (E F : Type)
    (beforeBaptism afterMortalFault : E)
    (intendedChange : E → F)
    (newLife repairedLife : F)
    (firstPurpose : intendedChange beforeBaptism = newLife)
    (secondPurpose : intendedChange afterMortalFault = repairedLife)
    (differentEnds : newLife ≠ repairedLife)
    : beforeBaptism ≠ afterMortalFault := fun h => differentEnds (firstPurpose.symm.trans ((congrArg intendedChange h).trans secondPurpose))

end Aquinas.Tertia
