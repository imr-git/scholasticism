import Scholasticism.Aquinas.ReligiousCommunitiesAndEnds

namespace Aquinas.EntranceAndCommitment

/-- II-II.189.1, co.. Aquinas treats religious observances as removing impediments to charity so that their help can extend to a beginner. -/
theorem training_can_help_a_beginner_before_the_intended_perfection_is_attained
    {P : Type}
    (beginning removesObstacleThroughTraining helpedByDiscipline : P → Prop)
    (novice : P)
    (inexperienced : beginning novice)
    (practice : removesObstacleThroughTraining novice)
    (means : ∀ p, removesObstacleThroughTraining p → helpedByDiscipline p) :
    ∃ p, beginning p ∧ helpedByDiscipline p := ⟨novice, inexperienced, means novice practice⟩

/-- II-II.189.2, co.. Aquinas invokes the earlier account of vows to give one reason for praising the undertaking of entry. -/
theorem vowing_entry_orders_the_promised_work_to_divine_service
    {A : Type}
    (promisedToGod orderedToDivineService actOfReligion : A → Prop)
    (entry : A)
    (promise : promisedToGod entry)
    (endOfPromise : ∀ a, promisedToGod a → orderedToDivineService a)
    (worship : ∀ a, orderedToDivineService a → actOfReligion a) :
    actOfReligion entry := Aquinas.VowsAndPromise.vowing_refers_a_promised_work_to_divine_service promisedToGod orderedToDivineService actOfReligion entry promise endOfPromise worship

/-- II-II.189.3, co.. Aquinas distinguishes immediate obligation from a vow whose date or condition determines when entry is owed. -/
theorem a_qualified_promise_becomes_due_when_its_stated_condition_is_fulfilled
    {C T : Type}
    (effective : C → T → Prop)
    (promised : C → Prop)
    (owedAt : T → Prop)
    (condition : C)
    (timeOfEntry : T)
    (vow : promised condition)
    (fulfillment : effective condition timeOfEntry)
    (fidelity : ∀ c t, promised c → effective c t → owedAt t) :
    owedAt timeOfEntry := fidelity condition timeOfEntry vow fulfillment

/-- II-II.189.4, co.. Aquinas makes the obligation of the vow follow the intended content and distinguishes entry for a trial from permanent profession. -/
theorem a_promise_of_trial_entry_need_not_include_a_promise_to_remain
    {A : Type}
    (intended boundByVow : A → Prop)
    (trial permanentStay : A)
    (entry : intended trial)
    (limited : ¬ intended permanentStay)
    (scopeOfVow : ∀ a, boundByVow a ↔ intended a) :
    boundByVow trial ∧ ¬ boundByVow permanentStay := ⟨(scopeOfVow trial).2 entry, fun h => limited ((scopeOfVow permanentStay).1 h)⟩

/-- II-II.189.5, co.. Under the historical canonical distinctions Aquinas cites, reception for upbringing can precede eligibility for solemn profession. -/
theorem receiving_upbringing_in_a_community_and_being_capable_of_solemn_profession_differ
    {P : Type}
    (receivedForUpbringing eligibleToProfess solemnlyProfessed : P → Prop)
    (child : P)
    (admission : receivedForUpbringing child)
    (stageOfLife : ¬ eligibleToProfess child)
    (canonicalRule : ∀ p, solemnlyProfessed p → eligibleToProfess p) :
    ∃ p, receivedForUpbringing p ∧ ¬ solemnlyProfessed p := ⟨child, admission, fun h => stageOfLife (canonicalRule child h)⟩

/-- II-II.189.6, co.. Aquinas conditions entry when children require care on provision for their upbringing and also considers the needs of parents. -/
theorem a_dependent_childs_unprovided_need_can_preclude_immediate_entry
    {P : Type}
    (hasUnprovidedDependents mayEnterNow : P → Prop)
    (candidate : P)
    (need : hasUnprovidedDependents candidate)
    (duty : ∀ p, mayEnterNow p → ¬ hasUnprovidedDependents p) :
    ¬ mayEnterNow candidate := fun h => duty candidate h need

/-- II-II.189.7, co.. Aquinas returns to his distinction between the pastoral charge of a priest and the permanent bond he attributes to a bishop. -/
theorem the_possibility_of_leaving_a_revocable_cure_differs_from_a_perpetual_charge
    {P : Type}
    (sacredOrder holdsCharge permanentlyBound : P → Prop)
    (cleric : P)
    (ordination : sacredOrder cleric)
    (appointment : holdsCharge cleric)
    (removable : ¬ permanentlyBound cleric) :
    ¬ (∀ p, sacredOrder p → holdsCharge p → permanentlyBound p) := Aquinas.CharityAndTheStateOfPerfection.sacred_order_and_a_revocable_charge_do_not_entail_a_perpetual_office sacredOrder holdsCharge permanentlyBound cleric ordination appointment removable

/-- II-II.189.8, co.. Aquinas weighs stability and scandal against exceptional necessity or considerable benefit in changing communities. -/
theorem a_preference_for_novelty_is_insufficient_to_justify_transfer
    {C : Type}
    (necessity substantialBenefit justifiedTransfer : C → Prop)
    (change : C)
    (withoutNecessity : ¬ necessity change)
    (withoutGain : ¬ substantialBenefit change)
    (grounds : ∀ c, justifiedTransfer c → necessity c ∨ substantialBenefit c) :
    ¬ justifiedTransfer change := fun h => (grounds change h).elim withoutNecessity withoutGain

/-- II-II.189.9, co.. Aquinas identifies compulsion and false promises among the disorders that can corrupt encouragement to enter. -/
theorem a_good_end_does_not_remove_the_wrong_of_coercion_or_deceit_in_recruitment
    {A : Type}
    (encouragesEntry coerces honestInvitation : A → Prop)
    (pressure : A)
    (objectOfAppeal : encouragesEntry pressure)
    (violentMeans : coerces pressure)
    (voluntariness : ∀ a, honestInvitation a → ¬ coerces a) :
    ¬ (∀ a, encouragesEntry a → honestInvitation a) := fun h => voluntariness pressure (h pressure objectOfAppeal) violentMeans

/-- II-II.189.10, co.. Aquinas distinguishes judgment about the goodness of entering from deliberation about how and in which community to enter. -/
theorem certainty_about_an_end_can_leave_room_for_counsel_about_its_means
    {D : Type}
    (settled openToCounsel : D → Prop)
    (endOfLife mannerOfEntry : D)
    (settledGood : settled endOfLife)
    (practicalQuestion : openToCounsel mannerOfEntry)
    (onlyDoubtful : ∀ d, openToCounsel d → ¬ settled d) :
    settled endOfLife ∧ ¬ settled mannerOfEntry := ⟨settledGood, onlyDoubtful mannerOfEntry practicalQuestion⟩

end Aquinas.EntranceAndCommitment
