import Scholasticism.Aquinas.JusticeAndInjustice

namespace Aquinas.JusticeAndJudgment

/-- II-II.60.1, co.. The judge’s office consists in determining what is due in a case, requiring the disposition which relates the judge to the just object. -/
theorem right_judgment_determines_the_just_in_a_particular_case
    {C R : Type}
    (correct : C → R → Prop)
    (due : C → R)
    (caseInPoint : C)
    (finding : R)
    (ruling : correct caseInPoint finding)
    (measure : ∀ c r, correct c r → r = due c) :
    ∃ r, correct caseInPoint r ∧ r = due caseInPoint := ⟨finding, ruling, measure caseInPoint finding ruling⟩


structure Judgment where
  justDisposition : Prop
  authority : Prop
  soundReason : Prop

def Admissible (j : Judgment) : Prop :=
  j.justDisposition ∧ j.authority ∧ j.soundReason

/-- II-II.60.2, co. A tribunal can satisfy two of Aquinas’s conditions while a rash finding fails the third. -/
theorem right_disposition_and_authority_still_require_sound_reason :
    ∃ j : Judgment, j.justDisposition ∧ j.authority ∧ ¬ Admissible j :=
  ⟨⟨True, True, False⟩, trivial, trivial, fun h => h.2.2⟩

/-- II-II.60.3, co.. Aquinas distinguishes the first movements of suspicion from treating slight evidence as grounds for a firm adverse judgment. -/
theorem slight_indications_do_not_warrant_a_definitive_condemnation
    {C : Type}
    (slightOnly sufficientEvidence warrantedCondemnation : C → Prop)
    (doubtful : C)
    (appearance : slightOnly doubtful)
    (insufficiency : ∀ c, slightOnly c → ¬ sufficientEvidence c)
    (judgment : ∀ c, warrantedCondemnation c → sufficientEvidence c) :
    ¬ warrantedCondemnation doubtful := fun h => insufficiency doubtful appearance (judgment doubtful h)

/-- II-II.60.4, co.. Aquinas treats an unsupported adverse opinion of a neighbor as an injury and requires a compelling reason to impose it. -/
theorem a_doubt_without_sufficient_cause_leaves_an_adverse_interpretation_unwarranted
    {C : Type}
    (adequateCause rightlyAdverse : C → Prop)
    (disputed : C)
    (uncertain : ¬ adequateCause disputed)
    (respect : ∀ c, rightlyAdverse c → adequateCause c) :
    ¬ rightlyAdverse disputed := fun h => uncertain (respect disputed h)

/-- II-II.60.5, co.. The written formulation of natural right and a positive norm’s dependence on enactment exemplify different modes of grounding. -/
theorem a_written_rule_can_record_one_requirement_and_constitute_another
    {L : Type}
    (groundedByEnactment recorded : L → Prop)
    (natural positive : L)
    (priorGround : ¬ groundedByEnactment natural)
    (enactment : groundedByEnactment positive)
    (writing : recorded natural ∧ recorded positive) :
    natural ≠ positive ∧ recorded natural ∧ recorded positive := ⟨fun h => priorGround (h.symm ▸ enactment), writing⟩

/-- II-II.60.6, co. The authority condition of the earlier analysis excludes a purportedly binding determination made outside the office concerned. -/
theorem a_finding_beyond_the_judges_authority_fails_the_judicial_conditions
    (j : Judgment) (noPublicAuthority : ¬ j.authority) : ¬ Admissible j :=
  fun acceptable => noPublicAuthority acceptable.2.1

end Aquinas.JusticeAndJudgment
