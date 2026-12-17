import Scholasticism.Aquinas.JusticeAndTheAccused

namespace Aquinas.JusticeAndWitnesses

/-- II-II.70.1, co.. Aquinas distinguishes a duty to give evidence when its absence threatens an innocent person from cases in which no such need exists. -/
theorem witnessing_to_save_an_innocent_person_appeals_to_a_positive_duty
    {P C : Type}
    (needsTestimony : C → Prop)
    (hasEvidence oughtToAssist : P → C → Prop)
    (witness : P)
    (danger : C)
    (need : needsTestimony danger)
    (knowledge : hasEvidence witness danger)
    (help : ∀ p c, needsTestimony c → hasEvidence p c → oughtToAssist p c) :
    oughtToAssist witness danger := help witness danger need knowledge

/-- II-II.70.2, co.. Judgments concerning contingent facts can have the evidential force appropriate to their subject while falling short of demonstrative necessity. -/
theorem converging_testimony_can_supply_judicial_warrant_without_necessity
    {C : Type}
    (warrantsOrdinaryJudgment infallible : C → Prop)
    (testimony : C)
    (convergence : warrantsOrdinaryJudgment testimony)
    (fallibility : ¬ infallible testimony) :
    ¬ (∀ c, warrantsOrdinaryJudgment c → infallible c) := fun h => fallibility (h testimony convergence)

/-- II-II.70.3, co.. Aquinas distinguishes a person’s capacity to give reliable evidence in a particular case from the further question of culpable wrongdoing. -/
theorem a_limit_on_testimonial_competence_need_not_allege_personal_guilt
    {P : Type}
    (reliableInMatter guilty admittedOnGroundOfReliability : P → Prop)
    (witness : P)
    (limitation : ¬ reliableInMatter witness)
    (faultless : ¬ guilty witness)
    (competence : ∀ p, admittedOnGroundOfReliability p → reliableInMatter p) :
    ¬ admittedOnGroundOfReliability witness ∧ ¬ guilty witness := ⟨fun h => limitation (competence witness h), faultless⟩

/-- II-II.70.4, co.. The article distinguishes the falsehood itself, violation of an oath, and deprivation of another’s due. -/
theorem false_sworn_testimony_can_join_perjury_with_an_injury_to_the_neighbor
    {A : Type}
    (falselySworn deprivesOfDue perjury injustice : A → Prop)
    (deposition : A)
    (oath : falselySworn deposition)
    (deprivation : deprivesOfDue deposition)
    (swornTruth : ∀ a, falselySworn a → perjury a)
    (injury : ∀ a, deprivesOfDue a → injustice a) :
    perjury deposition ∧ injustice deposition := ⟨swornTruth deposition oath, injury deposition deprivation⟩

end Aquinas.JusticeAndWitnesses
