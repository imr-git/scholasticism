import Scholasticism.Aquinas.ModestyAndOtherActs

namespace Aquinas.HumilityAndAspiration

/-- II-II.161.1, co.. The former checks unmeasured aspiration while the latter resists despair about what can rightly be attempted. -/
theorem humility_and_magnanimity_can_concur_on_the_same_due_undertaking
    {A : Type}
    (checksPresumption resistsDespair fitsCapacity : A → Prop)
    (undertaking : A)
    (humble : checksPresumption undertaking)
    (greatSouled : resistsDespair undertaking)
    (proportion : fitsCapacity undertaking) :
    ∃ a, fitsCapacity a ∧ checksPresumption a ∧ resistsDespair a := ⟨undertaking, proportion, humble, greatSouled⟩

/-- II-II.161.2, co.. The article distinguishes the cognitive rule of humility from the appetitive restraint the virtue elicits. -/
theorem knowledge_of_a_limit_can_direct_the_appetite_without_being_its_act
    {P : Type}
    (knowsLimit canDirectDesire restrainsDesire : P → Prop)
    (person : P)
    (recognition : knowsLimit person)
    (direction : ∀ p, knowsLimit p → canDirectDesire p)
    (response : restrainsDesire person) :
    canDirectDesire person ∧ restrainsDesire person := ⟨direction person recognition, response⟩

/-- II-II.161.3, co.. Humility can refer to a particular good in another through a differently indexed comparison of persons and gifts. -/
theorem recognizing_a_neighbors_gift_does_not_require_denying_a_gift_in_oneself
    {P G : Type}
    (hasGift : P → G → Prop)
    (selfPerson neighbor : P)
    (first second : G)
    (neighborGift : hasGift neighbor first ∧ ¬ hasGift selfPerson first)
    (ownGift : hasGift selfPerson second) :
    ∃ g, hasGift neighbor g ∧ ¬ hasGift selfPerson g ∧ (∃ h, hasGift selfPerson h) := ⟨first, neighborGift.1, neighborGift.2, ⟨second, ownGift⟩⟩

/-- II-II.161.4, co.. Aquinas assigns humility to the broad field of modesty through restraint of disproportionate hope. -/
theorem humility_can_be_allied_to_temperance_through_its_restraining_mode
    {V : Type}
    (restrainsImmoderateHope sharesTemperateMode allied : V → Prop)
    (humility : V)
    (restraint : restrainsImmoderateHope humility)
    (likeness : ∀ v, restrainsImmoderateHope v → sharesTemperateMode v)
    (alliance : ∀ v, sharesTemperateMode v → allied v) :
    allied humility := alliance humility (likeness humility restraint)

/-- II-II.161.5, co.. Aquinas values humility’s broad dispositional work while assigning priority to virtues directly reaching the ultimate end. -/
theorem disposing_the_appetite_to_right_order_and_having_the_last_end_as_object_differ
    {V : Type}
    (disposesToOrder reachesLastEnd ranksFirst : V → Prop)
    (humility : V)
    (disposition : disposesToOrder humility)
    (indirect : ¬ reachesLastEnd humility)
    (priority : ∀ v, ranksFirst v → reachesLastEnd v) :
    ∃ v, disposesToOrder v ∧ ¬ ranksFirst v := ⟨humility, disposition, fun h => indirect (priority humility h)⟩

/-- II-II.161.6, co.. Aquinas reads the degrees of humility through its root in reverence, its interior exercise, and its manifestation in speech and gesture. -/
theorem a_disposition_can_be_manifested_by_different_outward_signs
    {A P : Type}
    (signifiesHumilityOf : A → P → Prop)
    (words gesture : A)
    (monk : P)
    (speech : signifiesHumilityOf words monk)
    (bearing : signifiesHumilityOf gesture monk)
    (distinct : words ≠ gesture) :
    ∃ a c p, signifiesHumilityOf a p ∧ signifiesHumilityOf c p ∧ a ≠ c := ⟨words, gesture, monk, speech, bearing, distinct⟩

end Aquinas.HumilityAndAspiration
