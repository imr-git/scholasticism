import Scholasticism.Aquinas.JusticeInActAndOmission

namespace Aquinas.JusticeAndAnnexedVirtues


structure Debt where
  towardAnother : Prop
  equivalentReturn : Prop
  legallyDue : Prop

def StrictJustice (d : Debt) : Prop :=
  d.towardAnother ∧ d.equivalentReturn ∧ d.legallyDue

/-- II-II.80.1, co. Religion can concern a debt for which an equal return is impossible, while duties of courtesy can fall short of strict legal debt. -/
theorem an_obligation_to_another_can_fall_short_of_strict_repayment_in_two_ways
    (religion courtesy : Debt)
    (worship : religion.towardAnother) (unrepayable : ¬ religion.equivalentReturn)
    (social : courtesy.towardAnother) (notCompellable : ¬ courtesy.legallyDue) :
    (religion.towardAnother ∧ ¬ StrictJustice religion) ∧
      (courtesy.towardAnother ∧ ¬ StrictJustice courtesy) :=
  ⟨⟨worship, fun h => unrepayable h.2.1⟩, social, fun h => notCompellable h.2.2⟩

/-- II-II.80.1, arg. 1. If an act fully instantiates commutative justice, it cannot be annexed precisely as falling short of strict justice under that description. -/
theorem the_first_objection_treats_public_recompense_as_a_species_of_strict_justice
    {A : Type}
    (isCommutative meetsStrict merelyAnnexed : A → Prop)
    (act : A)
    (recompense : isCommutative act)
    (species : ∀ a, isCommutative a → meetsStrict a)
    (incomplete : ∀ a, merelyAnnexed a → ¬ meetsStrict a) :
    ¬ merelyAnnexed act := fun h => incomplete act h (species act recompense)

/-- II-II.80.1, arg. 2. The objection points to items in Macrobius absent from the Ciceronian list, challenging completeness if coverage is measured simply by explicit names. -/
theorem macrobiuss_extra_names_challenge_an_enumeration_by_names
    {V : Type}
    (macrobius cicero : V → Prop)
    (innocence : V)
    (named : macrobius innocence)
    (absent : ¬ cicero innocence) :
    ¬ (∀ v, macrobius v → cicero v) := fun h => absent (h innocence named)

/-- II-II.80.1, arg. 3. A third division of duties lists obedience under a name missing from Cicero’s list. -/
theorem obligations_toward_superiors_and_inferiors_supply_another_basis_of_enumeration
    {V : Type}
    (thirdList cicero : V → Prop)
    (obedience : V)
    (classification : thirdList obedience)
    (absent : ¬ cicero obedience) :
    ∃ v, thirdList v ∧ ¬ cicero v := ⟨obedience, classification, absent⟩

/-- II-II.80.1, arg. 4. The objection uses an entry in Andronicus as evidence that an enumeration by explicit names differs from Cicero’s. -/
theorem andronicuss_catalogue_includes_an_entry_for_equitable_exchange
    {V : Type}
    (andronicus cicero : V → Prop)
    (exchange : V)
    (one : andronicus exchange)
    (other : ¬ cicero exchange) :
    ¬ (∀ v, andronicus v ↔ cicero v) := fun h => other ((h exchange).mp one)

/-- II-II.80.1, arg. 5. If a list claimed all allied forms of equity as explicit members, its omission of epieikeia would refute that claim. -/
theorem the_equity_objection_turns_on_the_domain_of_the_enumeration
    {V : Type}
    (equitable listed : V → Prop)
    (epieikeia : V)
    (equity : equitable epieikeia)
    (omission : ¬ listed epieikeia) :
    ¬ (∀ v, equitable v → listed v) := fun h => omission (h epieikeia equity)

/-- II-II.80.1, ad 1. The reply distinguishes seeking redress before a judge from the determination that proceeds from the judge’s office. -/
theorem requesting_a_judgment_and_exercising_the_judges_office_are_distinct
    {A : Type}
    (seeksFinding exercisesJurisdiction : A → Prop)
    (request : A)
    (petition : seeksFinding request)
    (distinction : ¬ exercisesJurisdiction request) :
    ¬ (∀ a, seeksFinding a → exercisesJurisdiction a) := fun h => distinction (h request petition)

/-- II-II.80.1, ad 2. Macrobius’s integral classification includes the preservation of justice through avoiding wrong, an office already distinguished in q.79. -/
theorem innocence_can_enter_macrobiuss_list_through_avoidance_of_wrong
    {A : Type}
    (innocent avoidsWrong preservesEquality : A → Prop)
    (act : A)
    (innocence : innocent act)
    (abstention : ∀ a, innocent a → avoidsWrong a)
    (existingOrder : ∀ a, avoidsWrong a → preservesEquality a) :
    preservesEquality act := existingOrder act (abstention act innocence)

/-- II-II.80.1, ad 3. The reply includes observance of promises under truthfulness while allowing truthfulness to extend to further acts. -/
theorem fidelity_in_a_promise_can_be_included_under_truthfulness
    {A : Type}
    (keepsPromise truthful : A → Prop)
    (utterance : A)
    (inclusion : ∀ a, keepsPromise a → truthful a)
    (broader : truthful utterance)
    (noPromise : ¬ keepsPromise utterance) :
    (∀ a, keepsPromise a → truthful a) ∧ ¬ (∀ a, truthful a → keepsPromise a) := ⟨inclusion, fun h => noPromise (h utterance broader)⟩

/-- II-II.80.1, ad 4. An intrinsically equitable exchange belongs to strict justice, so its appearance in Andronicus cannot force it into an enumeration restricted to annexed habits. -/
theorem andronicuss_good_exchange_belongs_to_particular_justice
    {A : Type}
    (equitableExchange strict annexedOnly : A → Prop)
    (act : A)
    (equivalence : equitableExchange act)
    (species : ∀ a, equitableExchange a → strict a)
    (scope : ∀ a, annexedOnly a → ¬ strict a) :
    ¬ annexedOnly act := fun h => scope act h (species act equivalence)

/-- II-II.80.1, ad 5. A distinction between legal and particular justice limits the inference from the presence of equity in one list to its omission from another. -/
theorem equity_is_annexed_to_legal_justice_under_the_relevant_description
    {V : Type}
    (alliedToLegal alliedToParticular : V → Prop)
    (equity : V)
    (legal : alliedToLegal equity)
    (otherScope : ¬ alliedToParticular equity) :
    ¬ (∀ v, alliedToLegal v → alliedToParticular v) := fun h => otherScope (h equity legal)

end Aquinas.JusticeAndAnnexedVirtues
