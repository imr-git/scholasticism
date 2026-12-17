import Scholasticism.Aquinas.PrudenceAndNegligence

namespace Aquinas.PrudenceAndItsCounterfeits

/-- II-II.55.1, co.. Treating bodily goods as final fails if the end governing the whole of practical reasoning must be adequate for complete beatitude. -/
theorem treating_a_bodily_good_as_one_final_end_misorders_the_whole_life
    {G : Type}
    (bodily adequate : G → Prop)
    (chosenAsUltimate : G → Prop)
    (endGood : G)
    (object : bodily endGood)
    (finalChoice : chosenAsUltimate endGood)
    (limit : ∀ g, bodily g → ¬ adequate g) :
    ¬ (∀ g, chosenAsUltimate g → adequate g) := fun h => limit endGood object (h endGood finalChoice)

/-- II-II.55.2, co.. Taking food for bodily support provides a counterexample to treating all bodily care as choosing a bodily good as the ultimate end. -/
theorem care_for_the_body_can_be_subordinate_to_a_worthy_end
    {A : Type}
    (bodilyCare subordinateToWorthyEnd makesBodyUltimate : A → Prop)
    (nourishment : A)
    (food : bodilyCare nourishment)
    (health : subordinateToWorthyEnd nourishment)
    (order : ∀ a, subordinateToWorthyEnd a → ¬ makesBodyUltimate a) :
    ¬ (∀ a, bodilyCare a → makesBodyUltimate a) := fun h => order nourishment health (h nourishment food)

/-- II-II.55.3, co.. The distinction between an apparent end and deceptive means allows the latter to be identified even when the end pursued is good. -/
theorem a_bad_end_and_false_means_are_independent_sources_of_misjudgment
    {A : Type}
    (goodEnd falseMeans soundPractice : A → Prop)
    (course : A)
    (purpose : goodEnd course)
    (means : falseMeans course)
    (rectitude : ∀ a, soundPractice a → ¬ falseMeans a) :
    goodEnd course ∧ ¬ soundPractice course := ⟨purpose, fun h => rectitude course h means⟩

/-- II-II.55.4, co.. Aquinas distinguishes the devising of an apparently right course from the further act of carrying the deception into effect. -/
theorem carrying_out_a_deceptive_plan_presupposes_but_exceeds_devising_it
    {A : Type}
    (devised carriedOut : A → Prop)
    (plan : A)
    (design : devised plan)
    (unfinished : ¬ carriedOut plan) :
    ¬ (∀ a, devised a → carriedOut a) := fun h => unfinished (h plan design)

/-- II-II.55.5, co.. A deceptive utterance can fall within deceitful execution without being an instance of the narrower category specified by action in deed. -/
theorem the_general_execution_of_deceit_is_broader_than_fraud_in_deeds
    {A : Type}
    (deceitfulUtterance executedDeceit fraudByDeed : A → Prop)
    (utterance : A)
    (speech : deceitfulUtterance utterance)
    (execution : ∀ a, deceitfulUtterance a → executedDeceit a)
    (scope : ¬ fraudByDeed utterance) :
    ¬ (∀ a, executedDeceit a → fraudByDeed a) := fun h => scope (h utterance (execution utterance speech))

/-- II-II.55.6, co.. The Gospel argument retains the actor’s due work while excluding a disordered primacy given to temporal concerns. -/
theorem trust_in_providence_is_compatible_with_due_temporal_care
    {A : Type}
    (caresForTemporal displacesSpiritual : A → Prop)
    (duty : A)
    (presentWork : caresForTemporal duty)
    (proportion : ¬ displacesSpiritual duty) :
    ¬ (∀ a, caresForTemporal a → displacesSpiritual a) := fun h => proportion (h duty presentWork)

/-- II-II.55.7, co.. Aquinas reads Matthew’s concern about tomorrow in light of the due time for action, thereby distinguishing an appropriate concern from premature preoccupation. -/
theorem a_real_future_need_may_still_be_attended_to_at_the_wrong_time
    {A T : Type}
    (concern : A → Prop)
    (fittingAt : A → T → Prop)
    (futureBusiness : A)
    (today tomorrow : T)
    (realNeed : concern futureBusiness)
    (dueTime : fittingAt futureBusiness tomorrow)
    (premature : ¬ fittingAt futureBusiness today) :
    concern futureBusiness ∧ today ≠ tomorrow := ⟨realNeed, fun h => premature (h.symm ▸ dueTime)⟩

/-- II-II.55.8, co.. Aquinas connects avarice with the misuse of practical reasoning in matters governed by justice. -/
theorem a_disordered_interest_in_external_goods_can_supply_a_motive_for_false_means
    {A G : Type}
    (desiredUnduly : G → Prop)
    (employsFalseMeans : A → Prop)
    (soughtBy : G → A → Prop)
    (motiveOf : G → A → Prop)
    (gain : G)
    (act : A)
    (avarice : desiredUnduly gain)
    (injustice : employsFalseMeans act)
    (direction : soughtBy gain act)
    (finalCausation : ∀ g a, desiredUnduly g → soughtBy g a → motiveOf g a) :
    employsFalseMeans act ∧ (∃ g, desiredUnduly g ∧ motiveOf g act) := ⟨injustice, gain, avarice, finalCausation gain act avarice direction⟩

end Aquinas.PrudenceAndItsCounterfeits
