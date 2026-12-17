import Scholasticism.Aquinas.JusticeAndInsult

namespace Aquinas.JusticeAndDetraction

/-- II-II.73.1, co.. Aquinas distinguishes kinds of damaging speech by the object toward which the speaker’s act is ordered. -/
theorem reputation_and_honor_distinguish_detraction_from_insult
    {A G : Type}
    (goodHarmed : A → G)
    (detraction insult : A)
    (reputation honor : G)
    (absentPerson : goodHarmed detraction = reputation)
    (affront : goodHarmed insult = honor)
    (goods : reputation ≠ honor) :
    detraction ≠ insult := fun h => goods (absentPerson.symm.trans ((congrArg goodHarmed h).trans affront))

/-- II-II.73.2, co.. Aquinas extends the earlier principle of restitution to an injury affecting a person’s good name. -/
theorem unjust_damage_to_reputation_can_give_rise_to_a_duty_of_repair
    {A P : Type}
    (unjustlyImpairsName deprivesOfGood owesRepair : A → P → Prop)
    (speech : A)
    (neighbor : P)
    (wrong : unjustlyImpairsName speech neighbor)
    (reputation : ∀ a p, unjustlyImpairsName a p → deprivesOfGood a p)
    (restitution : ∀ a p, deprivesOfGood a p → owesRepair a p) :
    owesRepair speech neighbor := restitution speech neighbor (reputation speech neighbor wrong)

/-- II-II.73.3, co.. The article compares offenses against the neighbor through the good lost and separately considers the ease with which an unpremeditated word arises. -/
theorem the_kind_of_good_injured_and_the_acts_deliberateness_are_distinct_measures
    {A : Type}
    (seriouslyHarms premeditated : A → Prop)
    (utterance : A)
    (damage : seriouslyHarms utterance)
    (sudden : ¬ premeditated utterance) :
    ¬ (∀ a, seriouslyHarms a → premeditated a) := fun h => sudden (h utterance damage)

/-- II-II.73.4, co.. The hearer’s active encouragement of injurious speech supplies a ground of complicity Aquinas distinguishes from mere physical presence. -/
theorem encouraging_detraction_can_make_the_hearer_a_participant
    {P A : Type}
    (encourages cooperates : P → A → Prop)
    (unjustSpeech : A → Prop)
    (hearer : P)
    (speech : A)
    (assistance : encourages hearer speech)
    (wrong : unjustSpeech speech)
    (consent : ∀ p a, encourages p a → unjustSpeech a → cooperates p a) :
    cooperates hearer speech := consent hearer speech assistance wrong

end Aquinas.JusticeAndDetraction
