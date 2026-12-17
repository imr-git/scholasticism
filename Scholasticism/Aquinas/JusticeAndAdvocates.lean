import Scholasticism.Aquinas.JusticeAndWitnesses

namespace Aquinas.JusticeAndAdvocates

/-- II-II.71.1, co.. Aquinas treats representation of those without means as a work of mercy binding under concrete conditions of need and ability. -/
theorem the_affirmative_duty_of_advocacy_depends_on_unmet_need
    {C : Type}
    (vulnerable noOtherHelp canAssist duty : C → Prop)
    (litigation : C)
    (need : vulnerable litigation)
    (gap : noOtherHelp litigation)
    (means : canAssist litigation)
    (mercy : ∀ c, vulnerable c → noOtherHelp c → canAssist c → duty c) :
    duty litigation := mercy litigation need gap means

/-- II-II.71.2, co.. A case of necessity can overcome an objection of propriety in Aquinas’s historical classification without making an impossible performance possible. -/
theorem an_obstacle_of_propriety_differs_from_inability_to_act
    {C : Type}
    (inappropriateInOrdinaryCase possible inNecessityAllowed : C → Prop)
    (caseInPoint : C)
    (ordinary : inappropriateInOrdinaryCase caseInPoint)
    (necessity : inNecessityAllowed caseInPoint)
    (feasibility : ∀ c, inNecessityAllowed c → possible c) :
    inappropriateInOrdinaryCase caseInPoint ∧ possible caseInPoint := ⟨ordinary, feasibility caseInPoint necessity⟩

/-- II-II.71.3, co.. The article distinguishes an advocate who knowingly assists a wrong from one who reasonably believes the cause just. -/
theorem intentional_assistance_in_an_unjust_claim_requires_knowledge_of_its_injustice
    {P : Type}
    (understandsInjustice knowinglyAssists outwardlyAssists : P → Prop)
    (advocate : P)
    (work : outwardlyAssists advocate)
    (mistake : ¬ understandsInjustice advocate)
    (knowledge : ∀ p, knowinglyAssists p → understandsInjustice p) :
    outwardlyAssists advocate ∧ ¬ knowinglyAssists advocate := ⟨work, fun h => mistake (knowledge advocate h)⟩

/-- II-II.71.4, co.. Aquinas evaluates an advocate’s fee by the work, circumstances, and applicable custom when gratuitous service is not otherwise owed. -/
theorem reasonable_compensation_for_labor_differs_from_an_excessive_demand
    {F : Type}
    (moderate dueForLabor unjustByExcess : F → Prop)
    (fee : F)
    (measure : moderate fee)
    (work : dueForLabor fee)
    (excess : ∀ f, unjustByExcess f → ¬ moderate f) :
    dueForLabor fee ∧ ¬ unjustByExcess fee := ⟨work, fun h => excess fee h measure⟩

end Aquinas.JusticeAndAdvocates
