/-! Disputation XXXVI.

Which constituents belong to what a body is? Suárez distinguishes the matter and form of the whole,
its capacity for spatial extension, and its actual dimensions.

Section arguments and Latin references are indexed in docs/suarez/substances.md. -/

namespace Suarez.DMXXXVI

/-- DM XXXVI.1, §§2–7, 10–13. -/
theorem material_and_corporeal_substance {α : Type u}
    (MaterialSubstance CorporealSubstance Substantial CapableOfThreeDimensionalExtension
      ImmaterialWithoutBodilyParts
      : α → Prop)
    (ConstitutesMaterialWhole : α → α → α → Prop)
    (x : α)
    (material_constitution : MaterialSubstance x ↔ (∃ m f, ConstitutesMaterialWhole m f x))
    (bodily_capacity : CorporealSubstance x ↔ Substantial x ∧ CapableOfThreeDimensionalExtension x)
    (constitution_yields_capacity : ∀ m f, ConstitutesMaterialWhole m f x →
      Substantial x ∧ CapableOfThreeDimensionalExtension x)
    (alternatives_for_substance : Substantial x → (∃ m f, ConstitutesMaterialWhole m f x) ∨ ImmaterialWithoutBodilyParts x)
    (spirits_lack_spatial_capacity : ImmaterialWithoutBodilyParts x → ¬ CapableOfThreeDimensionalExtension x) :
    (MaterialSubstance x ↔ CorporealSubstance x) ∧ (MaterialSubstance x → CapableOfThreeDimensionalExtension x) := by
  have dimensions : MaterialSubstance x → Substantial x ∧ CapableOfThreeDimensionalExtension x :=
    fun h => (material_constitution.mp h).elim (fun m ⟨f,hf⟩ => constitution_yields_capacity m f hf)
  refine ⟨⟨fun material => bodily_capacity.mpr (dimensions material), ?_⟩, fun material => (dimensions material).2⟩
  intro body
  obtain ⟨sub,apt⟩ := bodily_capacity.mp body
  exact (alternatives_for_substance sub).elim material_constitution.mpr (fun spirit => (spirits_lack_spatial_capacity spirit apt).elim)

/-- DM XXXVI.1, §§2–7, 10–13. -/
theorem corporeality_survives_loss_of_actual_quantity {α : Type u}
    (MaterialFormAndMatterAt CorporealAt HasActualDimensionsAt : α → α → Prop)
    (x w : α)
    (constitution_retained : MaterialFormAndMatterAt x w)
    (constitution_suffices : ∀ y v, MaterialFormAndMatterAt y v → CorporealAt y v)
    (actual_dimensions_absent : ¬ HasActualDimensionsAt x w) :
    ¬ (∀ y v, CorporealAt y v ↔ HasActualDimensionsAt y v) := by
  exact fun identifies => actual_dimensions_absent ((identifies x w).mp (constitution_suffices x w constitution_retained))

/-- DM XXXVI.2, §§3–13, 15–16. -/
theorem matter_belongs_to_the_essential_whole {α : Type u}
    (MatterOf FormOf IntrinsicPrinciple EssentialPart : α → α → Prop)
    (m f x : α)
    (material_part : MatterOf m x)
    (formal_part : FormOf f x)
    (distinct_principles : m ≠ f)
    (matter_is_intrinsic : ∀ y, MatterOf y x → IntrinsicPrinciple y x)
    (form_is_intrinsic : ∀ y, FormOf y x → IntrinsicPrinciple y x)
    (intrinsic_parts_essential : ∀ y, IntrinsicPrinciple y x → EssentialPart y x) :
    EssentialPart m x ∧ EssentialPart f x ∧ ¬ (∀ p, EssentialPart p x → p = f) := by
  exact ⟨intrinsic_parts_essential m (matter_is_intrinsic m material_part), intrinsic_parts_essential f (form_is_intrinsic f formal_part), fun only => distinct_principles (only m (intrinsic_parts_essential m (matter_is_intrinsic m material_part)))⟩

/-- DM XXXVI.3, §§7–15, 17–18. -/
theorem whole_and_united_parts {α : Type u}
    (Constituent : α → α → Prop)
    (w u m f : α)
    (same_constituents : ∀ p, Constituent p w ↔ Constituent p u)
    (form_in_whole : Constituent f w)
    (form_not_in_matter : ¬ Constituent f m)
    (matter_in_whole : Constituent m w)
    (matter_not_in_form : ¬ Constituent m f)
    (constitution_suffices_for_identity : (∀ p, Constituent p w ↔ Constituent p u) → w = u) :
    w = u ∧ w ≠ m ∧ w ≠ f := by
  exact ⟨constitution_suffices_for_identity same_constituents, fun eq => form_not_in_matter (eq ▸ form_in_whole), fun eq => matter_not_in_form (eq ▸ matter_in_whole)⟩

end Suarez.DMXXXVI
