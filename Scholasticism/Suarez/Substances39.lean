/-! Disputation XXXIX.

Do Aristotle’s nine categories capture the basic ways an accident can characterize a substance?
Suárez tests both their coverage and the claim that all nine have one common intrinsic nature.

Section arguments and Latin references are indexed in docs/suarez/substances.md. -/

namespace Suarez.DMXXXIX

/-- DM XXXIX.1, §§8–9, 13–20. -/
theorem categorical_immediacy_with_crosscutting_divisions {α : Type u}
    (InHighestGenus OnSameSideOfDivision : α → α → Prop)
    (a b k l : α)
    (first_category : InHighestGenus a k)
    (second_category : InHighestGenus b l)
    (distinct_categories : k ≠ l)
    (shared_classification : OnSameSideOfDivision a b) :
    ¬ (∀ x y i j, OnSameSideOfDivision x y → InHighestGenus x i → InHighestGenus y j → i = j) := by
  exact fun determines => distinct_categories (determines a b k l shared_classification first_category second_category)

/-- DM XXXIX.1, §§5–9, 16–20. -/
theorem no_common_intermediate_genus_of_first_diverse_genera {α : Type u}
    (DistinctBasicCategories SpecifiesGenericNatureOf IntermediateEssentialKindOf : α → α → Prop)
    (k l : α)
    (basic_categories : DistinctBasicCategories k l)
    (no_common_generic_nature : ∀ x y, DistinctBasicCategories x y →
      ¬ (∃ d, SpecifiesGenericNatureOf d x ∧ SpecifiesGenericNatureOf d y))
    (genus_specifies_nature : ∀ p x, IntermediateEssentialKindOf p x → SpecifiesGenericNatureOf p x) :
    ¬ (∃ p, IntermediateEssentialKindOf p k ∧ IntermediateEssentialKindOf p l) := by
  exact fun ⟨p,hk,hl⟩ => no_common_generic_nature k l basic_categories ⟨p, genus_specifies_nature p k hk, genus_specifies_nature p l hl⟩

/-- DM XXXIX.2, §§18–24, 29–34, 36–43. -/
theorem inductive_sufficiency_of_the_nine_genera {α : Type u}
    (CategoricalAccident IntrinsicForm ExternallyGroundedDescription Quantity Quality Relation
      FallsUnderRemainingSixCategories Acts Undergoes Where When Position WearingOrEquipment
      : α → Prop)
    (initial_survey : ∀ x, CategoricalAccident x → IntrinsicForm x ∨ ExternallyGroundedDescription x)
    (intrinsic_inventory : ∀ x, IntrinsicForm x → Quantity x ∨ Quality x ∨ Relation x ∨ FallsUnderRemainingSixCategories x)
    (external_inventory : ∀ x, CategoricalAccident x →
      ExternallyGroundedDescription x → Quantity x ∨ Quality x ∨ Relation x ∨ FallsUnderRemainingSixCategories x)
    (remaining_six : ∀ x, FallsUnderRemainingSixCategories x ↔ Acts x ∨ Undergoes x ∨ Where x ∨ When x ∨ Position x ∨ WearingOrEquipment x) :
    ∀ x, CategoricalAccident x → Quantity x ∨ Quality x ∨ Relation x ∨ Acts x ∨ Undergoes x ∨ Where x ∨ When x ∨ Position x ∨ WearingOrEquipment x := by
  intro x acc
  have covered := (initial_survey x acc).elim (intrinsic_inventory x) (external_inventory x acc)
  exact covered.elim Or.inl (fun rest => Or.inr (rest.elim Or.inl
    (fun rest => Or.inr (rest.elim Or.inl (fun mode => Or.inr ((remaining_six x).mp mode))))))

/-- DM XXXIX.2, §§32–40. -/
theorem extrinsic_denomination_needs_three_conditions {α : Type u}
    (NewExternallyGroundedCategory SimplePredication CharacterizesSubjectInItsOwnRight
      ReducibleToKnownKind
      : α → Prop)
    (d : α)
    (conditions_for_new_category : NewExternallyGroundedCategory d →
      SimplePredication d ∧ CharacterizesSubjectInItsOwnRight d ∧ ¬ ReducibleToKnownKind d)
    (failed_condition : ¬ SimplePredication d ∨ (¬ CharacterizesSubjectInItsOwnRight d) ∨ ReducibleToKnownKind d) :
    ¬ NewExternallyGroundedCategory d := by
  intro newGenus
  obtain ⟨simple,formal,fresh⟩ := conditions_for_new_category newGenus
  exact failed_condition.elim (fun h => h simple) (fun h => h.elim (fun n => n formal) fresh)

/-- DM XXXIX.3, §§12–18. -/
theorem analogy_across_all_genera_and_local_univocity {α : Type u}
    (SameSenseAcrossAllCategories : Prop)
    (CategoricalAccident IntrinsicallyModifiesBearer : α → Prop)
    (BothIntrinsicallyModifyABearer SameSenseAsIntrinsicModification : α → α → Prop)
    (a b q k : α)
    (uniformity_test : SameSenseAcrossAllCategories →
      (∀ x y, CategoricalAccident x → CategoricalAccident y → (IntrinsicallyModifiesBearer x ↔ IntrinsicallyModifiesBearer y)))
    (intrinsic_example : CategoricalAccident a)
    (external_example : CategoricalAccident b)
    (intrinsic_determination : IntrinsicallyModifiesBearer a)
    (external_determination : ¬ IntrinsicallyModifiesBearer b)
    (two_intrinsic_forms : BothIntrinsicallyModifyABearer q k)
    (restricted_common_sense : ∀ x y, BothIntrinsicallyModifyABearer x y → SameSenseAsIntrinsicModification x y) :
    (¬ SameSenseAcrossAllCategories) ∧ SameSenseAsIntrinsicModification q k := by
  exact ⟨fun all => external_determination ((uniformity_test all a b intrinsic_example external_example).mp intrinsic_determination), restricted_common_sense q k two_intrinsic_forms⟩

end Suarez.DMXXXIX
