/-! Disputation XXIX.

The dispute separates three claims with different burdens of proof. There is an unproduced being,
one source accounts for the observable world, and there could be only one such independent being.

Section arguments and Latin references are indexed in docs/suarez/substances.md. -/

namespace Suarez.DMXXIX

/-- DM XXIX.1, §§18–32, 38–42. -/
theorem uncaused_source_from_dependence {α : Type u}
    (RealBeing CausesEntireOrder : α → Prop)
    (Produces : α → α → Prop)
    (external_source_principle : (∀ x, RealBeing x → (∃ y, Produces y x)) → (∃ z, ¬ RealBeing z ∧ CausesEntireOrder z))
    (causes_are_real : ∀ z, CausesEntireOrder z → RealBeing z) :
    ∃ x, RealBeing x ∧ ¬ (∃ y, Produces y x) := by
  apply Classical.byContradiction
  intro none
  have all : ∀ x, RealBeing x → (∃ y, Produces y x) := by
    intro x real
    apply Classical.byContradiction
    intro h
    exact none ⟨x, real, h⟩
  obtain ⟨z, outside, source⟩ := external_source_principle all
  exact outside (causes_are_real z source)

/-- DM XXIX.1, §§26–34. -/
theorem intermediate_causes_with_a_first_source {α : Type u}
    (Produces CausallyDerivesFrom : α → α → Prop)
    (Intermediate : α → Prop)
    (g : α)
    (first_unproduced : ¬ (∃ y, Produces y g))
    (intermediate_derivation : ∀ x, Intermediate x → CausallyDerivesFrom x g)
    (intermediate_production : ∀ x, Intermediate x → (∃ y, Produces y x)) :
    ∃ z, (¬ (∃ y, Produces y z)) ∧ (¬ Intermediate z) ∧ (∀ x, Intermediate x → CausallyDerivesFrom x z) := by
  exact ⟨g, first_unproduced, fun middle => first_unproduced (intermediate_production g middle), intermediate_derivation⟩

/-- DM XXIX.1, §§26–29. -/
theorem the_totality_of_dependent_beings {α : Type u}
    (RealBeing DependentTotality : α → Prop)
    (InTotality EfficientCauseOf CauseOfTotality : α → α → Prop)
    (t : α)
    (nonempty : ∃ x, RealBeing x)
    (exhaustive_membership : ∀ x, InTotality x t ↔ RealBeing x)
    (collective_dependence : (∃ x, InTotality x t) →
      (∀ x, InTotality x t → (∃ c, EfficientCauseOf c x)) → DependentTotality t)
    (external_source : DependentTotality t → (∃ c, CauseOfTotality c t ∧ ¬ InTotality c t))
    (causes_are_real : ∀ c, CauseOfTotality c t → RealBeing c) :
    ∃ x, RealBeing x ∧ ¬ (∃ c, EfficientCauseOf c x) := by
  apply Classical.byContradiction
  intro noFirst
  obtain ⟨a,real⟩ := nonempty
  have each : ∀ x, InTotality x t → (∃ c, EfficientCauseOf c x) := by
    intro x member
    apply Classical.byContradiction
    intro independent
    exact noFirst ⟨x,(exhaustive_membership x).mp member,independent⟩
  obtain ⟨c,cause,outside⟩ := external_source (collective_dependence ⟨a,(exhaustive_membership a).mpr real⟩ each)
  exact outside ((exhaustive_membership c).mpr (causes_are_real c cause))

/-- DM XXIX.2, §§4–7, 18–30, 32–37. -/
theorem one_source_of_the_ordered_universe {α : Type u}
    (Produces : α → α → Prop)
    (WithinNaturalInquiry BelongsToCreatedOrder : α → Prop)
    (g : α)
    (first_unproduced : ¬ (∃ y, Produces y g))
    (domain_restriction : ∀ x, WithinNaturalInquiry x → x ≠ g → BelongsToCreatedOrder x)
    (common_origin : ∀ x, BelongsToCreatedOrder x → Produces g x) :
    ∀ x, WithinNaturalInquiry x → ((¬ (∃ y, Produces y x)) ↔ x = g) := by
  intro x accessible
  constructor
  · intro unproduced
    by_cases eq : x = g
    · exact eq
    · exact (unproduced ⟨g, common_origin x (domain_restriction x accessible eq)⟩).elim
  · intro eq
    cases eq
    exact first_unproduced

/-- DM XXIX.2, §§18–30. -/
theorem interlocking_orders_exclude_independent_local_sources {α : Type u}
    (IndependentSourceOf OrdersInterdependent : α → α → Prop)
    (a b u v : α)
    (first_source : IndependentSourceOf a u)
    (second_source : IndependentSourceOf b v)
    (interdependence : OrdersInterdependent u v)
    (independent_sources_have_separate_domains : ∀ i j p q, IndependentSourceOf i p →
      IndependentSourceOf j q → i ≠ j → ¬ OrdersInterdependent p q) :
    a = b := by
  apply Classical.byContradiction
  intro separate
  exact independent_sources_have_separate_domains a b u v first_source second_source separate interdependence

/-- DM XXIX.3, §§1–2, 8–14, 24–32. -/
theorem uniqueness_after_an_existence_proof {α : Type u}
    (ExistsNecessarilyThroughItself : α → Prop)
    (GroundsIndividualDifferenceOf : α → α → Prop)
    (g : α)
    (independent_existence : ExistsNecessarilyThroughItself g)
    (differentiation_requires_ground : ∀ x, ExistsNecessarilyThroughItself x →
      x ≠ g → (∃ y, GroundsIndividualDifferenceOf y x))
    (independence_excludes_ground : ∀ x y, ExistsNecessarilyThroughItself x → ¬ GroundsIndividualDifferenceOf y x) :
    ∃ z, ExistsNecessarilyThroughItself z ∧ (∀ x, ExistsNecessarilyThroughItself x → x = z) := by
  refine ⟨g, independent_existence, ?_⟩
  intro x necessary
  by_cases eq : x = g
  · exact eq
  · obtain ⟨y, determines⟩ := differentiation_requires_ground x necessary eq
    exact (independence_excludes_ground x y necessary determines).elim

/-- DM XXIX.3, §§8–14. -/
theorem intrinsic_singularity_excludes_multiplication {α : Type u}
    (ExistsByEssence EssentiallyThisIndividual : α → Prop)
    (SameNatureAs : α → α → Prop)
    (g : α)
    (essential_existence : ExistsByEssence g)
    (individual_identity_essential : ∀ x, ExistsByEssence x → EssentiallyThisIndividual x)
    (shared_nature_excludes_essential_individuality : ∀ x, (∃ y, SameNatureAs y x ∧ y ≠ x) → ¬ EssentiallyThisIndividual x) :
    ∀ y, SameNatureAs y g → y = g := by
  intro y same
  apply Classical.byContradiction
  intro other
  exact shared_nature_excludes_essential_individuality g ⟨y,same,other⟩ (individual_identity_essential g essential_existence)

end Suarez.DMXXIX
