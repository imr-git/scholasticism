import Scholasticism.Aquinas.OathsAndTestimony

namespace Aquinas.AdjurationAndAuthority

/-- II-II.90.1, co.. An appeal to a nonsubject cannot oblige that person as the speaker can oblige himself by an oath. -/
theorem sacred_invocation_does_not_create_jurisdiction_over_another
    {P : Type}
    (subjectToSpeaker liableToCommand mayCompelByAdjuration : P → Prop)
    (other : P)
    (independence : ¬ subjectToSpeaker other)
    (jurisdiction : ∀ p, liableToCommand p → subjectToSpeaker p)
    (authority : ∀ p, mayCompelByAdjuration p → liableToCommand p) :
    ¬ mayCompelByAdjuration other := fun h => independence (jurisdiction other (authority other h))

/-- II-II.90.2, co.. Aquinas’s reading of Luke 10 distinguishes resistance to a spiritual adversary from seeking his cooperation. -/
theorem resisting_an_adversary_and_asking_him_for_assistance_have_different_ends
    {A : Type}
    (repelsHarm seeksAlliance allowedInOrdinaryCase : A → Prop)
    (resistance appeal : A)
    (defense : repelsHarm resistance)
    (authorized : ∀ a, repelsHarm a → allowedInOrdinaryCase a)
    (alliance : seeksAlliance appeal)
    (exclusion : ∀ a, seeksAlliance a → ¬ allowedInOrdinaryCase a) :
    allowedInOrdinaryCase resistance ∧ ¬ allowedInOrdinaryCase appeal := ⟨authorized resistance defense, exclusion appeal alliance⟩

/-- II-II.90.3, co.. The article distinguishes the thing moved from its mover in interpreting speech directed at a nonrational thing. -/
theorem the_operative_addressee_can_differ_from_the_nonrational_thing_addressed
    {P : Type}
    (canUnderstand actsAsMover : P → Prop)
    (creature mover : P)
    (nonrational : ¬ canUnderstand creature)
    (intelligible : canUnderstand mover)
    (agency : actsAsMover mover) :
    ∃ p, actsAsMover p ∧ p ≠ creature := ⟨mover, agency, fun h => nonrational (h ▸ intelligible)⟩

end Aquinas.AdjurationAndAuthority
