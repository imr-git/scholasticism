import Scholasticism.Aquinas.LyingAndSignification

namespace Aquinas.PretenseAndHypocrisy

/-- II-II.111.1, co.. The argument about due signification applies also to deliberate outward signs enacted without words. -/
theorem a_deed_can_carry_the_false_signification_of_a_lie
    {A : Type}
    (feigns truthfullySignifies goodAsSign : A → Prop)
    (deed : A)
    (pretense : feigns deed)
    (falseSign : ∀ a, feigns a → ¬ truthfullySignifies a)
    (goodness : ∀ a, goodAsSign a → truthfullySignifies a) :
    ¬ goodAsSign deed := Aquinas.LyingAndSignification.a_good_purpose_cannot_supply_a_missing_due_object feigns truthfullySignifies goodAsSign falseSign goodness deed pretense

/-- II-II.111.2, co.. Aquinas distinguishes assuming the appearance of another character from the broader class of deliberate feigning. -/
theorem hypocrisy_is_the_pretense_of_a_virtue_or_persona_one_lacks
    {A : Type}
    (hypocrisy feigning assumesPersona : A → Prop)
    (otherPretense : A)
    (specific : ∀ a, hypocrisy a → assumesPersona a)
    (other : feigning otherPretense)
    (withoutPersona : ¬ assumesPersona otherPretense) :
    ∃ a, feigning a ∧ ¬ hypocrisy a := ⟨otherPretense, other, fun h => withoutPersona (specific otherPretense h)⟩

/-- II-II.111.3, co.. Aquinas identifies the vice directly opposed to truthfulness by the false sign presented in the act. -/
theorem direct_opposition_of_hypocrisy_follows_its_representational_object
    {A : Type}
    (feignsVirtue misrepresentsSelf directlyOpposesTruth : A → Prop)
    (pretense : A)
    (mask : feignsVirtue pretense)
    (sign : ∀ a, feignsVirtue a → misrepresentsSelf a)
    (formalOpposition : ∀ a, misrepresentsSelf a → directlyOpposesTruth a) :
    directlyOpposesTruth pretense := formalOpposition pretense (sign pretense mask)

/-- II-II.111.4, co.. Appearing to have a further perfection that one lacks does not alone entail a will to dispense with holiness entirely. -/
theorem indifference_to_holiness_is_a_further_condition_beyond_mere_pretense
    {A : Type}
    (feignsPerfection indifferentToAllHoliness : A → Prop)
    (act : A)
    (appearance : feignsPerfection act)
    (retainsConcern : ¬ indifferentToAllHoliness act) :
    ¬ (∀ a, feignsPerfection a → indifferentToAllHoliness a) := fun h => retainsConcern (h act appearance)

end Aquinas.PretenseAndHypocrisy
