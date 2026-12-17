/-! Disputation XXXVII.

What makes something an accident of a subject? The question has different answers for a separable
feature, a dependent mode, and a description grounded in something external.

Section arguments and Latin references are indexed in docs/suarez/substances.md. -/

namespace Suarez.DMXXXVII

/-- DM XXXVII.1, §§2–5. -/
theorem physical_and_predicamental_accident {α : Type u}
    (PhysicalAccident IntrinsicNonessentialDetermination AccidentalCategoryMember : α → Prop)
    (q : α)
    (intrinsic_criterion : ∀ x, PhysicalAccident x ↔ IntrinsicNonessentialDetermination x)
    (category_membership : AccidentalCategoryMember q)
    (intrinsic_change_absent : ¬ IntrinsicNonessentialDetermination q) :
    (∀ x, PhysicalAccident x → IntrinsicNonessentialDetermination x) ∧ ¬ (∀ x, AccidentalCategoryMember x → PhysicalAccident x) := by
  exact ⟨fun x => (intrinsic_criterion x).mp, fun all => intrinsic_change_absent ((intrinsic_criterion q).mp (all q category_membership))⟩

/-- DM XXXVII.1, §§2–5. -/
theorem common_physical_concept_and_extrinsic_denominations {α : Type u}
    (PhysicalAccident RealAccidentalEntity IntrinsicAccidentalMode HasIntrinsicNonessentialFeature
      AccidentalCategoryMember ConceptOfOneSharedIntrinsicNature
      : α → Prop)
    (IntrinsicFeatureIn : α → α → Prop)
    (d : α)
    (intrinsic_cases : ∀ x, PhysicalAccident x → RealAccidentalEntity x ∨ IntrinsicAccidentalMode x)
    (entity_has_feature : ∀ x, RealAccidentalEntity x → HasIntrinsicNonessentialFeature x)
    (mode_has_feature : ∀ x, IntrinsicAccidentalMode x → HasIntrinsicNonessentialFeature x)
    (external_category_member : AccidentalCategoryMember d)
    (no_intrinsic_basis : ¬ (∃ k, IntrinsicFeatureIn k d))
    (shared_concept_requires_common_feature : ∀ k, ConceptOfOneSharedIntrinsicNature k →
      (∀ x, AccidentalCategoryMember x → IntrinsicFeatureIn k x)) :
    (∀ x, PhysicalAccident x → HasIntrinsicNonessentialFeature x) ∧ ¬ (∃ k, ConceptOfOneSharedIntrinsicNature k) := by
  constructor
  · exact fun x h => (intrinsic_cases x h).elim (entity_has_feature x) (mode_has_feature x)
  · exact fun ⟨k,hk⟩ => no_intrinsic_basis ⟨k,shared_concept_requires_common_feature k hk d external_category_member⟩

/-- DM XXXVII.2, §§3–11, 14–18. -/
theorem actual_and_aptitudinal_inherence {α : Type u}
    (AccidentExistingApartFrom SuitedToInhereIn ActuallyInheres ModalAccident ActuallyJoinedToBearer
      CharacterizesOnlyExternally
      : α → α → Prop)
    (e m s d : α)
    (separation : AccidentExistingApartFrom e s)
    (aptitude_persists : ∀ x y, AccidentExistingApartFrom x y → SuitedToInhereIn x y ∧ ¬ ActuallyInheres x y)
    (dependent_mode : ModalAccident m s)
    (mode_requires_bearer : ∀ x y, ModalAccident x y → ActuallyJoinedToBearer x y)
    (external_description : CharacterizesOnlyExternally d s)
    (no_inherence_required : ∀ x y, CharacterizesOnlyExternally x y → ¬ ActuallyInheres x y) :
    (SuitedToInhereIn e s ∧ ¬ ActuallyInheres e s) ∧ ActuallyJoinedToBearer m s ∧ ¬ ActuallyInheres d s := by
  exact ⟨aptitude_persists e s separation, mode_requires_bearer m s dependent_mode, no_inherence_required d s external_description⟩

/-- DM XXXVII.2, §§11–17. -/
theorem affection_through_a_power {α : Type u}
    (ImmediatelyInheresIn FacultyOf AffectsThroughIntermediateBearer : α → α → Prop)
    (a f s : α)
    (immediate_bearer : ImmediatelyInheresIn a f)
    (power_belongs_to_subject : FacultyOf f s)
    (no_immediate_inherence : ¬ ImmediatelyInheresIn a s)
    (mediated_dependence : ∀ x y z, ImmediatelyInheresIn x y → FacultyOf y z → AffectsThroughIntermediateBearer x z) :
    AffectsThroughIntermediateBearer a s ∧ ¬ ImmediatelyInheresIn a s := by
  exact ⟨mediated_dependence a f s immediate_bearer power_belongs_to_subject,no_immediate_inherence⟩

end Suarez.DMXXXVII
