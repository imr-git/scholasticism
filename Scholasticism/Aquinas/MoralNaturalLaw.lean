import Scholasticism.Aquinas.MoralEternalLaw

namespace Aquinas.MoralNaturalLaw

/-- I-II.94.1. The distinction between a principle retained and the habit retaining it prevents identifying the natural precept with an intellectual disposition. -/
theorem a_precept_held_habitually_differs_from_the_habit
    {D : Type}
    (retainedBy : D → D → Prop)
    (precept habit : D)
    (retention : retainedBy precept habit)
    (distinction : ∀ x, ¬ retainedBy x x) :
    precept ≠ habit := fun h => distinction habit (h ▸ retention)

/-- I-II.94.2. Under the first principle that good is to be done, goods belonging to natural inclinations supply more determinate natural precepts. -/
theorem natural_inclinations_specify_the_first_practical_precept
    {G : Type}
    (naturallyInclined apprehendedGood toBePursued : G → Prop)
    (life : G)
    (preservation : naturallyInclined life)
    (objectOfDesire : ∀ g, naturallyInclined g → apprehendedGood g)
    (firstPrecept : ∀ g, apprehendedGood g → toBePursued g) :
    toBePursued life := firstPrecept life (objectOfDesire life preservation)

/-- I-II.94.3. A practice discovered by deliberation can come under the natural direction to act according to reason without being prescribed in detail by first inclination. -/
theorem virtuous_action_as_such_differs_from_its_discovered_specification
    {A : Type}
    (rational underGeneralPrecept immediatelyDetermined : A → Prop)
    (practice : A)
    (goodPractice : rational practice)
    (general : ∀ x, rational x → underGeneralPrecept x)
    (discovery : ¬ immediatelyDetermined practice) :
    underGeneralPrecept practice ∧ ¬ immediatelyDetermined practice := ⟨general practice goodPractice, discovery⟩

/-- I-II.94.4. When return would entail serious harm, the ordinary conclusion about repayment loses its application in that case. -/
theorem exception_to_returning_a_deposit_leaves_the_common_principle
    {A : Type}
    (deposit harmfulReturn dueReturn : A → Prop)
    (dangerousCase : A)
    (entrusted : deposit dangerousCase)
    (danger : harmfulReturn dangerousCase)
    (judgmentRule : ∀ x, harmfulReturn x → ¬ dueReturn x) :
    ¬ (∀ x, deposit x → dueReturn x) := fun h => judgmentRule dangerousCase danger (h dangerousCase entrusted)

/-- I-II.94.5. An extension of a set of precepts preserves every original precept even if it adds further determinations. -/
theorem addition_of_a_determination_need_not_remove_a_first_precept
    {A : Type}
    (original added : A → Prop)
    (a : A)
    (principle : original a)
    (novel : ∃ x, added x ∧ ¬ original x) :
    (original a ∨ added a) ∧ ¬ (∀ x, original x ∨ added x → original x) := by
  refine ⟨Or.inl principle, ?_⟩
  rintro h
  obtain ⟨x, addition, distinct⟩ := novel
  exact distinct (h x (Or.inr addition))

/-- I-II.94.6. Passion can block the practical use here of a first principle a person still knows. -/
theorem failure_in_particular_application_does_not_erase_a_first_principle
    {A : Type}
    (knowsUniversal passionInterferes appliesHere : A → Prop)
    (a : A)
    (root : knowsUniversal a)
    (obstruction : passionInterferes a)
    (impediment : ∀ x, passionInterferes x → ¬ appliesHere x) :
    ¬ (∀ x, knowsUniversal x → appliesHere x) := Aquinas.MoralWeakness.knowledge_in_habit_does_not_entail_particular_application knowsUniversal passionInterferes appliesHere a root obstruction impediment

end Aquinas.MoralNaturalLaw
