import Scholasticism.Aquinas.NatureOfProphecy

namespace Aquinas.SourcesOfProphecy

/-- II-II.172.1, co. Aquinas distinguishes anticipating an outcome in its causes from seeing it in itself. The impossibility proved here concerns a forecast restricted to the shared observation. -/
theorem natural_observation_cannot_guarantee_a_contingent_outcome_when_the_causes_underdescribe_it
    {World Evidence : Type} (cause : World → Evidence) (outcome : World → Bool)
    (first second : World) (sameCause : cause first = cause second)
    (contingency : outcome first ≠ outcome second) :
    ¬ Aquinas.SignsAndForeknowledge.determinedBy cause outcome :=
  Aquinas.SignsAndForeknowledge.one_unchanged_observation_cannot_determine_two_opposite_futures
    cause outcome first second sameCause contingency

/-- II-II.172.2, co.. The intermediate angel transmits illumination under Aquinas’s premise that the lower receives divine gifts through a higher created order. -/
theorem angelic_mediation_preserves_the_divine_source_of_prophecy
    {G A : Type}
    (divine prophetic : G → Prop)
    (transmits : A → G → Prop)
    (gift : G)
    (revelation : prophetic gift)
    (source : ∀ g, prophetic g → divine g)
    (mediation : ∀ g, divine g → ∃ a, transmits a g) :
    divine gift ∧ ∃ a, transmits a gift := ⟨source gift revelation, mediation gift (source gift revelation)⟩

/-- II-II.172.3, co.. The divine cause can supply the recipient’s disposition when giving the gift, so antecedent natural aptitude fails as a necessary condition on that account. -/
theorem a_disposition_given_together_with_a_gift_need_not_preexist_it
    {P : Type}
    (preparedEarlier disposedOnReception receivesGift : P → Prop)
    (recipient : P)
    (novel : ¬ preparedEarlier recipient)
    (prepared : disposedOnReception recipient)
    (bestowed : receivesGift recipient) :
    ∃ p, receivesGift p ∧ disposedOnReception p ∧ ¬ preparedEarlier p := ⟨recipient, bestowed, prepared, novel⟩

/-- II-II.172.4, co.. Aquinas takes Paul’s supposition of prophecy without charity and distinguishes the public benefit of a gift from sanctifying grace in its bearer. -/
theorem a_prophetic_charism_can_serve_the_community_without_sanctifying_its_recipient
    {P : Type}
    (hasProphecy charity sanctifyingGrace : P → Prop)
    (speaker : P)
    (paulineGift : hasProphecy speaker)
    (paulineSupposition : ¬ charity speaker)
    (union : ∀ p, sanctifyingGrace p → charity p) :
    ¬ (∀ p, hasProphecy p → sanctifyingGrace p) := fun h => paulineSupposition (union speaker (h speaker paulineGift))

/-- II-II.172.5, co.. Aquinas distinguishes knowledge outside ordinary human reach that a created spirit can communicate from prophecy strictly so called. -/
theorem relative_superiority_of_knowledge_does_not_establish_divine_revelation
    {P : Type}
    (hiddenFromHumans communicatedByCreatedSpirit directlyAuthorized : P → Prop)
    (report : P)
    (surprise : hiddenFromHumans report)
    (createdWitness : communicatedByCreatedSpirit report)
    (lacksAuthority : ¬ directlyAuthorized report) :
    ∃ p, hiddenFromHumans p ∧ communicatedByCreatedSpirit p ∧ ¬ directlyAuthorized p := ⟨report, surprise, createdWitness, lacksAuthority⟩

/-- II-II.172.6, co.. Aquinas’s illustration allows a deceptive teacher to mix truths with falsehoods to gain credence. -/
theorem truth_in_one_statement_does_not_establish_the_truth_of_a_whole_teaching
    {P : Type}
    (teaches trueOf : P → Prop)
    (accurate falsehood : P)
    (firstReport : teaches accurate)
    (trueStatement : trueOf accurate)
    (secondReport : teaches falsehood)
    (falseStatement : ¬ trueOf falsehood) :
    (∃ p, teaches p ∧ trueOf p) ∧ ¬ (∀ p, teaches p → trueOf p) := ⟨⟨accurate, firstReport, trueStatement⟩, fun h => falseStatement (h falsehood secondReport)⟩

end Aquinas.SourcesOfProphecy
