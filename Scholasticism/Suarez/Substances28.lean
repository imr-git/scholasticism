/-! Disputation XXVIII.

What distinguishes a being that depends on a cause for its existence from one that exists
independently? Suárez asks how far this contrast supports a division between finite and infinite
perfection.

Section arguments and Latin references are indexed in docs/suarez/substances.md. -/

namespace Suarez.DMXXVIII

/-- DM XXVIII.1, §§3–8, 10–20. -/
theorem aseity_and_the_finite_infinite_division {α : Type u}
    (FinitePerfection UnlimitedPerfection Creature : α → Prop)
    (DependsForExistenceOn : α → α → Prop)
    (x : α)
    (finite_iff_received : FinitePerfection x ↔ (∃ y, DependsForExistenceOn x y))
    (unlimited_iff_not_finite : UnlimitedPerfection x ↔ ¬ FinitePerfection x)
    (creature_iff_received : Creature x ↔ (∃ y, DependsForExistenceOn x y)) :
    (UnlimitedPerfection x ↔ ¬ (∃ y, DependsForExistenceOn x y)) ∧ (FinitePerfection x ↔ Creature x) := by
  exact ⟨unlimited_iff_not_finite.trans ⟨fun n d => n (finite_iff_received.mpr d), fun n f => n (finite_iff_received.mp f)⟩, finite_iff_received.trans creature_iff_received.symm⟩

/-- DM XXVIII.1, §§8, 13–20. -/
theorem limitation_and_reception {α : Type u}
    (FinitePerfection : α → Prop)
    (BoundsPerfectionOf DegreeOfPerfectionReceivedBy DependsForExistenceOn MeasureOfReceivedPerfection
      : α → α → Prop)
    (x : α)
    (finite_iff_bounded : FinitePerfection x ↔ (∃ d, BoundsPerfectionOf d x))
    (bounds_are_received : ∀ d, BoundsPerfectionOf d x → DegreeOfPerfectionReceivedBy d x)
    (received_degree_has_source : ∀ d, DegreeOfPerfectionReceivedBy d x → (∃ y, DependsForExistenceOn x y))
    (received_being_has_measure : ∀ y, DependsForExistenceOn x y → (∃ d, MeasureOfReceivedPerfection d x))
    (measure_bounds_perfection : ∀ d, MeasureOfReceivedPerfection d x → BoundsPerfectionOf d x) :
    FinitePerfection x ↔ (∃ y, DependsForExistenceOn x y) := by
  constructor
  · intro finite
    obtain ⟨d, degree⟩ := finite_iff_bounded.mp finite
    exact received_degree_has_source d (bounds_are_received d degree)
  · intro received
    obtain ⟨y, fromSource⟩ := received
    obtain ⟨d, measure⟩ := received_being_has_measure y fromSource
    exact finite_iff_bounded.mpr ⟨d, measure_bounds_perfection d measure⟩

/-- DM XXVIII.1, §§7–16. -/
theorem aseity_necessity_and_purity {α : Type u}
    (CanCeaseToExist WithdrawsOwnExistence : α → Prop)
    (DependsForExistenceOn ReceptiveConstituentOf CanWithholdContinuedExistence : α → α → Prop)
    (x : α)
    (conditions_for_loss : CanCeaseToExist x → WithdrawsOwnExistence x ∨ (∃ c, DependsForExistenceOn x c))
    (no_self_withdrawal : ¬ WithdrawsOwnExistence x)
    (capacity_requires_source : ∀ p, ReceptiveConstituentOf p x → (∃ c, DependsForExistenceOn x c))
    (source_may_withhold : ∀ c, DependsForExistenceOn x c → CanWithholdContinuedExistence c x)
    (withdrawal_permits_loss : ∀ c, CanWithholdContinuedExistence c x → CanCeaseToExist x) :
    ((¬ (∃ c, DependsForExistenceOn x c)) ↔ ¬ CanCeaseToExist x) ∧ ((¬ (∃ c, DependsForExistenceOn x c)) → ¬ (∃ p, ReceptiveConstituentOf p x)) := by
  constructor
  · constructor
    · exact fun independent loss => (conditions_for_loss loss).elim no_self_withdrawal independent
    · exact fun necessary ⟨c,fromSource⟩ => necessary (withdrawal_permits_loss c (source_may_withhold c fromSource))
  · exact fun independent ⟨p,hp⟩ => independent (capacity_requires_source p hp)

/-- DM XXVIII.1, §§13–16. -/
theorem created_and_participated_being {α : Type u}
    (Created HasExistenceFromAnother ExistsThroughOwnNature : α → Prop)
    (ImmediatelyCreatedBy ComesFromCreatedConstituentsOf UltimatelyDependsForExistenceOn : α → α → Prop)
    (x g : α)
    (routes_of_creation : Created x → ImmediatelyCreatedBy x g ∨ ComesFromCreatedConstituentsOf x g)
    (direct_origin : ∀ y, ImmediatelyCreatedBy y g → UltimatelyDependsForExistenceOn y g)
    (indirect_origin : ∀ y, ComesFromCreatedConstituentsOf y g → UltimatelyDependsForExistenceOn y g)
    (dependence_implies_creation : ∀ y, UltimatelyDependsForExistenceOn y g → Created y)
    (participation_criterion : HasExistenceFromAnother x ↔ UltimatelyDependsForExistenceOn x g)
    (essential_existence_criterion : ExistsThroughOwnNature x ↔ ¬ HasExistenceFromAnother x) :
    (Created x ↔ HasExistenceFromAnother x) ∧ (ExistsThroughOwnNature x ↔ ¬ Created x) := by
  have equiv : Created x ↔ HasExistenceFromAnother x :=
    ⟨fun c => participation_criterion.mpr ((routes_of_creation c).elim (direct_origin x) (indirect_origin x)), fun p => dependence_implies_creation x (participation_criterion.mp p)⟩
  exact ⟨equiv, essential_existence_criterion.trans ⟨fun independent c => independent (equiv.mp c), fun c p => c (equiv.mpr p)⟩⟩

/-- DM XXVIII.2, §§7–16. -/
theorem exhaustive_in_substantial_perfection {α : Type u}
    (FinitePerfection InfinitePerfection : α → Prop)
    (DependsOn : α → α → Prop)
    (x : α)
    (finite_iff_dependent : FinitePerfection x ↔ (∃ y, DependsOn x y))
    (infinite_iff_independent : InfinitePerfection x ↔ ¬ (∃ y, DependsOn x y)) :
    (FinitePerfection x ∨ InfinitePerfection x) ∧ ¬ (FinitePerfection x ∧ InfinitePerfection x) := by
  constructor
  · by_cases h : ∃ y, DependsOn x y
    · exact Or.inl (finite_iff_dependent.mpr h)
    · exact Or.inr (infinite_iff_independent.mpr h)
  · exact fun h => infinite_iff_independent.mp h.2 (finite_iff_dependent.mp h.1)

/-- DM XXVIII.2, §§9–16. -/
theorem qualified_predication_by_nature {α : Type u}
    (HasNature CausesToExist : α → α → Prop)
    (p d h : α)
    (divine_nature : HasNature p d)
    (human_nature : HasNature p h)
    (divine_origin : ¬ (∃ c, CausesToExist c d))
    (human_origin : ∃ c, CausesToExist c h) :
    (HasNature p d ∧ ¬ (∃ c, CausesToExist c d)) ∧ (HasNature p h ∧ (∃ c, CausesToExist c h)) ∧ d ≠ h := by
  refine ⟨⟨divine_nature,divine_origin⟩, ⟨human_nature,human_origin⟩, ?_⟩
  intro eq
  cases eq
  exact divine_origin human_origin

/-- DM XXVIII.2, §§9–13. -/
theorem one_infinite_essence_in_distinct_relations {α : Type u}
    (HasAsItsEssence : α → α → Prop)
    (InfinitePerfection : α → Prop)
    (r s e : α)
    (relations_differ : r ≠ s)
    (first_essence : HasAsItsEssence r e)
    (second_essence : HasAsItsEssence s e)
    (essence_is_unique : ∀ x a b, HasAsItsEssence x a → HasAsItsEssence x b → a = b)
    (unbounded_essence : InfinitePerfection e) :
    r ≠ s ∧ (∀ a b, HasAsItsEssence r a → HasAsItsEssence s b → a = b ∧ InfinitePerfection a) := by
  refine ⟨relations_differ, ?_⟩
  intro a b ha hb
  have ea := essence_is_unique r a e ha first_essence
  have eb := essence_is_unique s b e hb second_essence
  exact ⟨ea.trans eb.symm, ea ▸ unbounded_essence⟩

/-- DM XXVIII.3, §§5–10, 14–22. -/
theorem intrinsic_but_ordered_attribution {α : Type u}
    (ExistsIntrinsically : α → Prop)
    (DependsForExistenceOn : α → α → Prop)
    (g c : α)
    (source_exists : ExistsIntrinsically g)
    (creature_exists : ExistsIntrinsically c)
    (creature_depends : DependsForExistenceOn c g)
    (source_independent : ∀ y, ¬ DependsForExistenceOn g y) :
    (ExistsIntrinsically g ∧ ExistsIntrinsically c) ∧ (DependsForExistenceOn c g ∧ ¬ DependsForExistenceOn g c) := by
  exact ⟨⟨source_exists, creature_exists⟩, creature_depends, source_independent c⟩

/-- DM XXVIII.3, §§14–17, 19–22. -/
theorem shared_concept_does_not_imply_uniformity {α : Type u}
    (ConceptAppliesTo : α → α → Prop)
    (AppliesInTheSameSenseTo : α → α → α → Prop)
    (DependsOnAnotherForExistence : α → Prop)
    (g c k : α)
    (common_application : ConceptAppliesTo k g ∧ ConceptAppliesTo k c)
    (uniformity_condition : ∀ x y, AppliesInTheSameSenseTo k x y →
      (DependsOnAnotherForExistence x ↔ DependsOnAnotherForExistence y))
    (creature_receives : DependsOnAnotherForExistence c)
    (source_does_not_receive : ¬ DependsOnAnotherForExistence g) :
    (ConceptAppliesTo k g ∧ ConceptAppliesTo k c) ∧ ¬ AppliesInTheSameSenseTo k g c := by
  exact ⟨common_application, fun uniform => source_does_not_receive ((uniformity_condition g c uniform).mpr creature_receives)⟩

end Suarez.DMXXVIII
