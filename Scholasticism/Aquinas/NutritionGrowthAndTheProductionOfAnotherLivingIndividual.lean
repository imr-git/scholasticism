import Scholasticism.Aquinas.ThreeKindsOfSoulFourGradesOfLifeAndFiveFamiliesOfPower

namespace Aquinas.Prima

/-- ST I. 78.2, arg. 1 Nature and vegetative life. -/
theorem calling_a_capacity_natural_would_exclude_it_from_life_only_if_the_two_classes_were_disjoint
    (Kind : Type)
    (feeding growth generation : Kind)
    (natural vital : Kind → Prop)
    (names : natural feeding ∧ natural growth ∧ natural generation)
    (exclusive : ∀ x, natural x → ¬ vital x)
    : ¬ vital feeding ∧ ¬ vital growth ∧ ¬ vital generation := by
  exact ⟨exclusive _ names.1,exclusive _ names.2.1,exclusive _ names.2.2⟩

/-- ST I. 78.2, arg. 2 Something comes to be in two ways. -/
theorem the_generation_of_lifeless_things_blocks_an_inference_from_generation_alone_to_a_vital_power
    (Kind : Type)
    (animal inanimate : Kind)
    (generated vital : Kind → Prop)
    (living : generated animal ∧ vital animal)
    (simple : generated inanimate ∧ ¬ vital inanimate)
    : (generated inanimate ∧ ¬ vital inanimate) ∧ animal ≠ inanimate ∧ ¬ (∀ x, generated x → vital x) := by
  exact ⟨simple,fun e => simple.2 (e ▸ living.2),fun all => simple.2 (all _ simple.1)⟩

/-- ST I. 78.2, arg. 3 Species and the size of an individual. -/
theorem one_cause_for_kind_and_size_in_an_inanimate_case_would_collapse_growth_into_generation_only_under_a_transfer_rule
    (Person Kind : Type)
    (lifeless living : Person)
    (givesKind givesSize : Person → Kind)
    (higher : Person → Person → Prop)
    (one : givesKind lifeless = givesSize lifeless)
    (ordered : higher living lifeless)
    (transfer : ∀ x y, higher y x → givesKind x = givesSize x → givesKind y = givesSize y)
    : givesKind living = givesSize living ∧ givesKind lifeless = givesSize lifeless := by
  exact ⟨transfer _ _ ordered one,one⟩

/-- ST I. 78.2, arg. 4 Giving and conserving life. -/
theorem identifying_the_source_of_existence_and_its_preservation_would_identify_generation_and_nutrition_if_both_concerned_the_same_subject_in_the_same_way
    (Person Kind : Type)
    (individual : Person)
    (origin keeper : Person → Kind)
    (generation nutrition : Kind)
    (beginning : origin individual = generation)
    (persistence : keeper individual = nutrition)
    (identity : ∀ x, origin x = keeper x)
    : generation = nutrition ∧ origin individual = nutrition := by
  have h := (identity individual).trans persistence
  exact ⟨beginning.symm.trans h,h⟩

/-- ST I. 78.2, s. c. Three operations in On the Soul. -/
theorem the_effects_of_feeding_can_preserve_a_mature_individual_without_entailing_growth_or_reproduction_on_each_occasion
    (Kind : Type)
    (maintenance : Kind)
    (fed grows reproduces : Kind → Prop)
    (food : fed maintenance)
    (sizeSteady : ¬ grows maintenance)
    (noOffspring : ¬ reproduces maintenance)
    : (fed maintenance ∧ ¬ grows maintenance ∧ ¬ reproduces maintenance) ∧ ¬ (∀ e, fed e → grows e ∨ reproduces e) := by
  exact ⟨⟨food,sizeSteady,noOffspring⟩,fun all => (all _ food).elim sizeSteady noOffspring⟩

/-- ST I. 78.2, co. Three effects required in a living subject. -/
theorem acquiring_existence_reaching_due_size_and_maintaining_size_can_be_differentiated_by_three_stages_of_one_life
    (Kind : Type)
    (birth maturity maintenance : Kind)
    (alive fullSize : Kind → Prop)
    (age : Kind → Nat)
    (initial : alive birth ∧ ¬ fullSize birth)
    (adult : alive maturity ∧ fullSize maturity)
    (preserved : alive maintenance ∧ fullSize maintenance)
    (later : age maturity < age maintenance)
    : (birth ≠ maturity ∧ maturity ≠ maintenance ∧ birth ≠ maintenance) ∧ ¬ (∀ t, alive t → fullSize t) := by
  exact ⟨⟨fun e => initial.2 (e ▸ adult.2),fun e => Nat.lt_irrefl _ (e ▸ later),fun e => initial.2 (e ▸ preserved.2)⟩,fun all => initial.2 (all _ initial.1)⟩

/-- ST I. 78.2, co. The consumer and the offspring. -/
theorem generation_can_preserve_the_kind_in_another_individual_while_nutrition_preserves_its_own_subject
    (Person Kind : Type)
    (parent offspring : Person)
    (generatedBy nourishedBy : Person → Person → Prop)
    (kind : Person → Kind)
    (reproduction : generatedBy offspring parent)
    (selfCause : ∀ x, ¬ generatedBy x x)
    (nutrition : nourishedBy parent parent)
    (likeness : kind offspring = kind parent)
    : (offspring ≠ parent ∧ kind offspring = kind parent ∧ nourishedBy parent parent) ∧ ¬ (∀ x y, kind x = kind y → x = y) := by
  have h := generation_reaches_another_individual Person parent offspring generatedBy nourishedBy reproduction selfCause nutrition
  exact ⟨⟨h.1,likeness,h.2⟩,fun all => h.1 (all _ _ likeness)⟩

/-- ST I. 78.2, co. An order among the three powers. -/
theorem nutrition_can_serve_reproduction_both_directly_and_by_supporting_the_growth_required_for_maturity
    (Kind : Type)
    (adult : Kind)
    (mature nourished grown canGenerate : Kind → Prop)
    (develop : ∀ x, canGenerate x → mature x)
    (growth : ∀ x, mature x → grown x)
    (nutrition : ∀ x, grown x → nourished x)
    (caseAdult : canGenerate adult)
    : (mature adult ∧ grown adult ∧ nourished adult) ∧ (∀ x, canGenerate x → nourished x) := by
  have h := fun x g => nutrition x (growth x (develop x g))
  exact ⟨⟨develop _ caseAdult,growth _ (develop _ caseAdult),h _ caseAdult⟩,h⟩

/-- ST I. 78.2, ad 1 Why these powers are called natural. -/
theorem using_a_natural_quality_as_an_instrument_is_compatible_with_an_intrinsic_living_principle
    (Kind : Type)
    (digestion : Kind)
    (usesQuality fromLife natural vital : Kind → Prop)
    (caseDigest : usesQuality digestion ∧ fromLife digestion)
    (instrument : ∀ x, usesQuality x → natural x)
    (living : ∀ x, fromLife x → vital x)
    : (natural digestion ∧ vital digestion) ∧ ¬ (∀ x, natural x → ¬ vital x) := by
  have h := instrument _ caseDigest.1
  have k := living _ caseDigest.2
  exact ⟨⟨h,k⟩,fun all => all _ h k⟩

/-- ST I. 78.2, ad 2 What the living parent contributes. -/
theorem an_intrinsic_contribution_from_the_parent_distinguishes_living_generation_from_the_externally_explained_case
    (Kind : Type)
    (reproduction inanimate : Kind)
    (generated contributed : Kind → Prop)
    (vital : generated reproduction ∧ contributed reproduction)
    (external : generated inanimate ∧ ¬ contributed inanimate)
    : (generated reproduction ∧ generated inanimate ∧ reproduction ≠ inanimate) ∧ ¬ (∀ e, generated e → contributed e) := by
  exact ⟨⟨vital.1,external.1,fun e => external.2 (e ▸ vital.2)⟩,fun all => external.2 (all _ external.1)⟩

/-- ST I. 78.2, ad 3 Formation and attaining full size. -/
theorem the_same_living_kind_at_birth_and_maturity_leaves_room_for_growth_under_a_different_description
    (Person Kind : Type)
    (newborn adult : Person)
    (kind : Person → Kind)
    (size : Person → Nat)
    (retained : kind newborn = kind adult)
    (increases : size newborn < size adult)
    : (kind newborn = kind adult ∧ size newborn ≠ size adult) ∧ ¬ (∀ x y, kind x = kind y → size x = size y) := by
  have h := Nat.ne_of_lt increases
  exact ⟨⟨retained,h⟩,fun all => h (all _ _ retained)⟩

/-- ST I. 78.2, ad 4 Replacement during continuing life. -/
theorem replacing_a_loss_in_the_same_individual_requires_nourishment_even_when_no_growth_in_size_occurs
    (before loss after replacement : Nat)
    (budget : after + loss = before + replacement)
    (matching : replacement = loss)
    (realLoss : 0 < loss)
    : after = before ∧ 0 < replacement ∧ ¬ before < after := by omega

end Aquinas.Prima
