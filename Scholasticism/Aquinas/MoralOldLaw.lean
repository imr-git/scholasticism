import Scholasticism.Aquinas.MoralChangeOfLaw

namespace Aquinas.MoralOldLaw

/-- I-II.98.1. Consonance with right reason establishes goodness while lack of the power to confer justifying grace limits perfection. -/
theorem the_old_law_can_be_good_and_incomplete
    {L : Type}
    (consonant good confersGrace perfect : L → Prop)
    (oldLaw : L)
    (rectitude : consonant oldLaw)
    (norm : ∀ x, consonant x → good x)
    (limitation : ¬ confersGrace oldLaw)
    (fulfillment : ∀ x, perfect x → confersGrace x) :
    good oldLaw ∧ ¬ perfect oldLaw := ⟨norm oldLaw rectitude, fun h => limitation (fulfillment oldLaw h)⟩

/-- I-II.98.2. Aquinas reads the law’s preparation for Christ as pointing to the same principal governor who brings the plan to fulfillment. -/
theorem preparation_and_fulfillment_belong_to_one_saving_order
    {W G E : Type}
    (governor : W → G)
    (principalOfEnd : E → G)
    (endOf : W → E)
    (law grace : W)
    (preparation : endOf law = endOf grace)
    (onePlan : ∀ x, governor x = principalOfEnd (endOf x)) :
    governor law = governor grace := (onePlan law).trans ((congrArg principalOfEnd preparation).trans (onePlan grace).symm)

/-- I-II.98.3. Mediation by angels belongs to the preparatory stage and can be consistent with divine authorship. -/
theorem a_minister_can_deliver_what_derives_from_a_principal_giver
    {L A : Type}
    (serves : A → A → Prop)
    (delivers authors : A → L → Prop)
    (god angel : A)
    (l : L)
    (commission : serves angel god)
    (mediation : delivers angel l)
    (mission : ∀ a p x, serves a p → delivers a x → authors p x) :
    delivers angel l ∧ authors god l := ⟨mediation, mission angel god l commission mediation⟩

/-- I-II.98.4. Aquinas derives the recipient of the Mosaic law from the gratuitous promise to the patriarchs and its messianic end. -/
theorem the_historical_choice_of_a_people_follows_the_prior_promise
    {P : Type}
    (inheritsPromise setApart receivesLaw : P → Prop)
    (people : P)
    (promise : inheritsPromise people)
    (election : ∀ x, inheritsPromise x → setApart x)
    (preparation : ∀ x, setApart x → receivesLaw x) :
    receivesLaw people := preparation people (election people promise)

/-- I-II.98.5. A universally binding natural precept and a positive observance specially imposed on a community can have different ranges of obligation. -/
theorem the_natural_and_positive_precepts_have_different_domains
    {P : Type}
    (inCommunity naturalDuty specialDuty : P → Prop)
    (outsider : P)
    (universal : ∀ x, naturalDuty x)
    (limit : ∀ x, specialDuty x → inCommunity x)
    (otherPeople : ¬ inCommunity outsider) :
    naturalDuty outsider ∧ ¬ specialDuty outsider := ⟨universal outsider, fun s => otherPeople (limit outsider s)⟩

/-- I-II.98.6. The obscuring of natural direction calls for aid while a preparatory order leads by stages toward grace. -/
theorem the_written_law_can_intervene_between_nature_and_grace
    {S : Type}
    (obscuresNaturalRule needsAid preparesForGrace fitsWrittenLaw : S → Prop)
    (age : S)
    (disorder : obscuresNaturalRule age)
    (stage : preparesForGrace age)
    (aid : ∀ x, obscuresNaturalRule x → needsAid x)
    (timing : ∀ x, needsAid x → preparesForGrace x → fitsWrittenLaw x) :
    fitsWrittenLaw age := timing age (aid age disorder) stage

end Aquinas.MoralOldLaw
