import Scholasticism.Aquinas.UnrequitedGivingAndTheFirstGift

namespace Aquinas.Prima

/-- ST I. 39.1, arg. 1 The objection from multiplying identical things. -/
theorem a_one_to_one_correspondence_of_subsisting_subjects_and_natures_would_preclude_three_in_one_essence
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (unity : nature father = nature son)
    (distinction : father ≠ son)
    : ¬ (∀ p q, nature p = nature q → p = q) ∧ (∃ p q, p ≠ q ∧ nature p = nature q) := ⟨fun count => distinction (count _ _ unity),father,son,distinction,unity⟩

/-- ST I. 39.1, arg. 2 Affirmation and denial. -/
theorem opposed_predications_would_establish_a_difference_of_reality_if_every_predicate_transferred_across_the_same_reality
    (Kind : Type)
    (person essence : Kind)
    (reality : Kind → Kind)
    (distinguished : Kind → Prop)
    (judgments : distinguished person ∧ ¬ distinguished essence)
    (univocal : ∀ x y, reality x = reality y → distinguished x → distinguished y)
    : reality person ≠ reality essence ∧ person ≠ essence := by
  have h := a_difference_of_predication_in_augustine_would_separate_realities_if_each_reality_had_only_one_mode Kind person essence reality distinguished judgments univocal
  exact ⟨h,fun e => h (congrArg reality e)⟩

/-- ST I. 39.1, arg. 3 What hypostasis appears to say. -/
theorem the_inference_from_hypostasis_to_a_distinct_underlying_subject_requires_real_subjection
    (Kind : Type)
    (person essence : Kind)
    (underlies : Kind → Kind → Prop)
    (subject : underlies person essence)
    (order : ∀ x, ¬ underlies x x)
    : person ≠ essence := fun e => order _ (e ▸ subject)

/-- ST I. 39.1, s. c. The genitive in person of the Father. -/
theorem augustines_person_of_the_father_is_the_father_himself_considered_in_his_being
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (personal : Kind → Prop)
    (paternal : Person → Prop)
    (unity : nature father = nature son)
    (absolute : personal (nature father))
    (paternity : paternal father)
    (distinct : ¬ paternal son)
    : personal (nature son) ∧ ¬ (∀ x, personal (nature x) → paternal x) := by
  have h := augustines_absolute_use_of_person_carries_a_common_predicate_without_carrying_fatherhood_to_the_son Person Kind father son nature personal paternal unity absolute paternity distinct
  exact ⟨h.1.2,h.2⟩

/-- ST I. 39.1, co. Simplicity and subsistence. -/
theorem taking_the_subsisting_person_as_intrinsic_excludes_an_additional_act_of_being_beside_the_divine_essence
    (Kind : Type)
    (person essence : Kind)
    (intrinsic : Kind → Prop)
    (reality account : Kind → Kind)
    (mentionsOpposite : Kind → Prop)
    (subsistence : intrinsic person)
    (simplicity : ∀ r, intrinsic r → reality r = reality essence)
    (relation : mentionsOpposite (account person))
    (absolute : ¬ mentionsOpposite (account essence))
    : (reality person = reality essence ∧ account person ≠ account essence) ∧ person ≠ essence := by
  have h := simplicity_removes_an_additional_act_of_being_without_removing_the_reference_to_an_opposite Kind person essence intrinsic reality account mentionsOpposite subsistence simplicity relation absolute
  exact ⟨h.1,fun e => h.1.2 (congrArg account e)⟩

/-- ST I. 39.1, co. The proposed account of relations standing alongside. -/
theorem a_merely_external_comparison_cannot_supply_the_intrinsic_subsistence_of_a_divine_person
    (Kind : Type)
    (fatherhood : Kind)
    (external refers subsists : Kind → Prop)
    (personal : subsists fatherhood ∧ refers fatherhood)
    (externalRule : ∀ r, external r → ¬ subsists r)
    : ¬ external fatherhood ∧ ¬ (∀ r, refers r → external r) := by
  have h : ¬ external fatherhood := fun e => externalRule _ e personal.1
  exact ⟨h,fun all => h (all _ personal.2)⟩

/-- ST I. 39.1, co. Counting in two respects. -/
theorem opposed_personal_bearers_can_be_distinguished_while_their_essence_is_numerically_one
    (Person Kind : Type)
    (father son : Person)
    (essence : Person → Kind)
    (opposed : Person → Person → Prop)
    (subsists personal : Person → Prop)
    (opposition : opposed father son)
    (irreflexive : ∀ p, ¬ opposed p p)
    (unity : essence father = essence son)
    (subjects : subsists father ∧ subsists son)
    (interpretation : ∀ p, subsists p → personal p)
    : (∃ p q, personal p ∧ personal q ∧ p ≠ q ∧ essence p = essence q) ∧ ¬ (∀ p q, personal p → personal q → p ≠ q → essence p ≠ essence q) := by
  have h := the_opposition_of_two_subsistent_relations_supplies_distinct_personal_subjects_with_the_same_essence Person Kind father son essence opposed subsists personal opposition irreflexive unity subjects interpretation
  obtain ⟨p,q,a,c,d,e⟩ := h.2
  exact ⟨⟨p,q,a,c,d,e⟩,fun all => all p q a c d e⟩

/-- ST I. 39.1, ad 1 What changes between creatures and God. -/
theorem a_distinction_by_a_subsisting_relation_is_unavailable_where_created_relations_are_non_subsistent
    (Kind : Type)
    (human divine : Kind)
    (subsisting groundsPersonalDifference : Kind → Prop)
    (created : ¬ subsisting human)
    (personal : subsisting divine ∧ groundsPersonalDifference divine)
    (requirement : ∀ x, groundsPersonalDifference x → subsisting x)
    : ¬ groundsPersonalDifference human ∧ ¬ (∀ x, ¬ groundsPersonalDifference x) := ⟨fun h => created (requirement _ h),fun all => all _ personal.2⟩

/-- ST I. 39.1, ad 2 The predicate is taken under different accounts. -/
theorem a_difference_of_conceptual_reference_can_preserve_opposed_predications_about_one_reality
    (Kind : Type)
    (person essence : Kind)
    (reality : Kind → Kind)
    (distinguished : Kind → Prop)
    (identity : reality person = reality essence)
    (personal : distinguished person)
    (absolute : ¬ distinguished essence)
    : person ≠ essence ∧ ¬ (∀ a b, reality a = reality b → distinguished a → distinguished b) := ⟨fun e => absolute (e ▸ personal),fun transfer => absolute (transfer _ _ identity personal)⟩

/-- ST I. 39.1, ad 3 A borrowed name for a subsisting subject. -/
theorem borrowing_the_name_suppositum_from_material_individuation_does_not_impose_a_material_substrate_in_god
    (Kind : Type)
    (material divine : Kind)
    (hypostasis hasMatter : Kind → Prop)
    (created : hypostasis material ∧ hasMatter material)
    (transferred : hypostasis divine)
    (incorporeal : ¬ hasMatter divine)
    : material ≠ divine ∧ ¬ (∀ x, hypostasis x → hasMatter x) := ⟨fun e => incorporeal (e ▸ created.2),fun all => incorporeal (all _ transferred)⟩

end Aquinas.Prima
