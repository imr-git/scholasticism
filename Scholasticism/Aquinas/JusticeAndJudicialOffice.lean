import Scholasticism.Aquinas.JusticeAndPossession

namespace Aquinas.JusticeAndJudicialOffice

/-- II-II.67.1, co.. Aquinas reads a judgment as a particular application of public law and locates the necessary jurisdiction in an ordinary or delegated office. -/
theorem a_commission_or_an_ordinary_office_must_reach_the_person_judged
    {P : Type}
    (ordinary commissioned bindingJudgment : P → Prop)
    (judge : P)
    (outsideOrdinary : ¬ ordinary judge)
    (noCommission : ¬ commissioned judge)
    (jurisdiction : ∀ p, bindingJudgment p → ordinary p ∨ commissioned p) :
    ¬ bindingJudgment judge := fun h => (jurisdiction judge h).elim outsideOrdinary noCommission

/-- II-II.67.2, co.. What a judge knows privately need not have been established by the testimony and records available in the judicial proceeding. -/
theorem private_knowledge_and_evidence_available_to_a_public_office_can_differ
    {F : Type}
    (personallyKnown establishedOnRecord : F → Prop)
    (fact : F)
    (privateKnowledge : personallyKnown fact)
    (record : ¬ establishedOnRecord fact) :
    ¬ (∀ f, personallyKnown f → establishedOnRecord f) := fun h => record (h fact privateKnowledge)

/-- II-II.67.3, co.. Aquinas appeals to Acts 25 for a hearing in which the accused can answer an accuser before a judge. -/
theorem the_offices_of_accusation_and_judgment_have_distinct_functions
    {P : Type}
    (accuses decides : P → Prop)
    (claimant adjudicator : P)
    (charge : accuses claimant)
    (hearing : decides adjudicator)
    (betweenParties : ¬ accuses adjudicator) :
    claimant ≠ adjudicator ∧ decides adjudicator := ⟨fun h => betweenParties (h ▸ charge), hearing⟩

/-- II-II.67.4, co.. A judge’s discretion may be limited by another’s right and by the scope of the public authority entrusted to the judge. -/
theorem forgiving_a_private_injury_does_not_alone_settle_the_public_office
    {C : Type}
    (privateClaimReleased competentToRelease lawfulRelease : C → Prop)
    (matter : C)
    (forgiveness : privateClaimReleased matter)
    (limitOfOffice : ¬ competentToRelease matter)
    (authority : ∀ c, lawfulRelease c → competentToRelease c) :
    privateClaimReleased matter ∧ ¬ lawfulRelease matter := ⟨forgiveness, fun h => limitOfOffice (authority matter h)⟩

end Aquinas.JusticeAndJudicialOffice
