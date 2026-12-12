import Scholasticism.Aquinas.MoralLawFulfillment

namespace Aquinas.MoralGospelPrecepts

/-- I-II.108.1. An outward practice with no necessary relation to faith working through love need not be fixed by the first institution of the Gospel. -/
theorem some_outward_determinations_are_left_to_human_judgment
    {A : Type}
    (fixedByGospel necessaryToGrace openForDecision : A → Prop)
    (practice : A)
    (contingent : ¬ necessaryToGrace practice)
    (scopeRule : ∀ x, fixedByGospel x → necessaryToGrace x)
    (discretion : ∀ x, ¬ fixedByGospel x → openForDecision x) :
    openForDecision practice := discretion practice (fun h => contingent (scopeRule practice h))

/-- I-II.108.2. A sacramental act introducing to grace and a moral act necessarily expressing virtue both fall within the scope of determinate Gospel instruction. -/
theorem exterior_commands_are_explained_by_entry_into_and_use_of_grace
    {A : Type}
    (introducesGrace requiredByVirtue determined : A → Prop)
    (sacrament moralAct : A)
    (entry : introducesGrace sacrament)
    (useOfGrace : requiredByVirtue moralAct)
    (direction : ∀ x, introducesGrace x ∨ requiredByVirtue x → determined x) :
    determined sacrament ∧ determined moralAct := ⟨direction sacrament (Or.inl entry), direction moralAct (Or.inr useOfGrace)⟩

/-- I-II.108.3. Hearing without doing falls short of the practical fulfillment required by the Sermon on the Mount. -/
theorem hearing_the_sermon_alone_falls_short_of_fulfilling_it
    {A : Type}
    (hears performs fulfills : A → Prop)
    (listener : A)
    (hearing : hears listener)
    (neglect : ¬ performs listener)
    (observance : ∀ x, fulfills x → performs x) :
    ¬ (∀ x, hears x → fulfills x) := fun h => neglect (observance listener (h listener hearing))

/-- I-II.108.4. An optional renunciation can expedite progress toward the end without being required of every agent. -/
theorem evangelical_counsel_respects_the_distinction_from_necessity
    {A : Type}
    (expedites obligatory counsel : A → Prop)
    (renunciation : A)
    (benefit : expedites renunciation)
    (optional : ¬ obligatory renunciation)
    (account : ∀ x, expedites x → ¬ obligatory x → counsel x) :
    counsel renunciation ∧ ¬ obligatory renunciation := ⟨account renunciation benefit optional, optional⟩

end Aquinas.MoralGospelPrecepts
