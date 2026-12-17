import Scholasticism.Aquinas.JusticeAndRestitution

namespace Aquinas.JusticeAndPartiality

/-- II-II.63.1, co. Aquinas’s objection to favor based on an irrelevant characteristic is exhibited by assigning equally weighted claimants unequal shares. -/
theorem equal_claims_require_equal_shares_under_the_distributive_measure
    (first second : Nat) :
    JusticeAndProportion.Proportionate 1 1 first second ↔ first = second := by
  simp [JusticeAndProportion.Proportionate]

/-- II-II.63.2, co.. The good of those to be served supplies a relevant consideration when distributing a ministry. -/
theorem fitness_for_a_spiritual_office_can_differ_from_a_comparison_of_personal_excellence
    {P : Type}
    (betterInGeneral fitterForOffice : P → P → Prop)
    (first second : P)
    (general : betterInGeneral first second)
    (office : fitterForOffice second first)
    (asymmetry : ∀ p q, fitterForOffice p q → ¬ fitterForOffice q p) :
    ¬ (∀ p q, betterInGeneral p q → fitterForOffice p q) := fun h => asymmetry second first office (h first second general)

/-- II-II.63.3, co.. Aquinas calls honor a testimony and distinguishes the ground an outward expression of honor actually acknowledges. -/
theorem honor_due_to_a_public_office_can_differ_from_favor_for_personal_wealth
    {G : Type}
    (relevantGround : G → Prop)
    (office wealthAlone : G)
    (publicService : relevantGround office)
    (mereRiches : ¬ relevantGround wealthAlone) :
    office ≠ wealthAlone := fun h => mereRiches (h ▸ publicService)

/-- II-II.63.4, co.. Replacing relevant claims with rank or personal favor breaks the equality to which a just judgment directs the parties. -/
theorem a_finding_based_on_irrelevant_identity_fails_equal_judgment
    {C : Type}
    (irrelevantFavor preservesEquality justFinding : C → Prop)
    (caseInPoint : C)
    (favor : irrelevantFavor caseInPoint)
    (distortion : ∀ c, irrelevantFavor c → ¬ preservesEquality c)
    (justice : ∀ c, justFinding c → preservesEquality c) :
    ¬ justFinding caseInPoint := fun h => distortion caseInPoint favor (justice caseInPoint h)

end Aquinas.JusticeAndPartiality
