import Scholasticism.Aquinas.TheGoodOfExistenceAndTheFaultOfTheSinner

namespace Aquinas.Prima

/-- ST I. 20.3, arg. 1 Impartial care in Wisdom. -/
theorem equal_care_for_all_implies_equal_gifts_only_if_equality_of_care_measures_the_good_given_to_the_recipient
    (Kind : Type)
    (ruler subject : Kind)
    (care gift : Kind → Nat)
    (wisdom : care ruler = care subject)
    (transfer : ∀ x y, care x = care y → gift x = gift y)
    : gift ruler = gift subject := transfer _ _ wisdom

/-- ST I. 20.3, arg. 2 Constancy in the divine essence. -/
theorem identifying_the_act_of_love_with_the_essence_entails_unchanged_intensity_in_that_act
    (Person Kind : Type)
    (x y : Person)
    (essence : Kind)
    (actFor : Person → Kind)
    (intensity : Kind → Nat)
    (simple : ∀ p, actFor p = essence)
    : intensity (actFor x) = intensity (actFor y) := congrArg intensity ((simple _).trans (simple _).symm)

/-- ST I. 20.3, arg. 3 The range of knowing and willing. -/
theorem a_common_reach_of_knowledge_will_and_love_excludes_comparison_only_with_a_common_measure
    (Kind : Type)
    (x y : Kind)
    (knowing loveMeasure : Kind → Nat)
    (knowledge : knowing x = knowing y)
    (transfer : ∀ a b, knowing a = knowing b → loveMeasure a = loveMeasure b)
    : loveMeasure x = loveMeasure y := transfer _ _ knowledge

/-- ST I. 20.3, s. c. The members and the only Son. -/
theorem augustines_gradation_of_bestowed_goods_is_compatible_with_love_of_all_that_is_made
    (Kind : Type)
    (created rational member son : Kind)
    (assignedGood : Kind → Nat)
    (source : Kind → Kind)
    (oneLove : Kind)
    (scale : assignedGood created < assignedGood rational ∧ assignedGood rational < assignedGood member ∧ assignedGood member < assignedGood son)
    (unity : ∀ p, source p = oneLove)
    : (assignedGood created < assignedGood son ∧ assignedGood rational < assignedGood son) ∧ source created = source son := by
  obtain ⟨a,b,c⟩ := scale
  have h := Lombard.the_hierarchy_of_recipients_can_be_strict_although_the_source_of_the_gifts_is_one created rational member son assignedGood source oneLove a b c unity
  exact ⟨h.1,h.2.1⟩

/-- ST I. 20.3, co. Two senses of loving more. -/
theorem an_undivided_divine_act_can_bestow_strictly_unequal_goods_on_two_recipients
    (Person Kind : Type)
    (x y : Person)
    (volition : Person → Kind)
    (received willedGood : Person → Nat)
    (unity : volition x = volition y)
    (difference : received y < received x)
    (gift : ∀ p, willedGood p = received p)
    : volition x = volition y ∧ willedGood y < willedGood x := unequal_gifts_with_an_undivided_act Person Kind Nat x y volition received willedGood (fun a b => b < a) unity difference gift

/-- ST I. 20.3, ad 1 The impartial governor and the goods conferred. -/
theorem equal_wisdom_in_governing_two_subjects_does_not_require_equal_allotments_to_them
    (Kind : Type)
    (x y : Kind)
    (wisdom gift : Kind → Nat)
    (governance : wisdom x = wisdom y)
    (allotment : gift x < gift y)
    : ¬ (∀ a b, wisdom a = wisdom b → gift a = gift b) := fun h => (Nat.ne_of_lt allotment) (h _ _ governance)

/-- ST I. 20.3, ad 2 A new gift in time. -/
theorem a_new_or_larger_created_gift_does_not_require_a_new_intrinsic_act_of_divine_love
    (Person Kind : Type)
    (before after : Person)
    (intrinsic : Person → Kind)
    (receives : Person → Prop)
    (unchanged : ∀ t, intrinsic t = intrinsic before)
    (earlier : ¬ receives before)
    (gift : receives after)
    : (¬ receives before ∧ receives after) ∧ intrinsic after = intrinsic before := by
  have h := Lombard.a_new_effect_of_love_does_not_require_a_new_intrinsic_act_of_loving before after intrinsic receives unchanged earlier gift
  exact ⟨h.1,h.2.1.symm⟩

/-- ST I. 20.3, ad 3 What the word love brings into the comparison. -/
theorem a_comparison_indexed_to_the_good_intended_is_not_a_comparison_of_the_intensity_of_understanding
    (Kind : Type)
    (first second : Kind)
    (intellectMeasure bestowedGood : Kind → Nat)
    (sameAct : intellectMeasure first = intellectMeasure second)
    (unequalGoods : bestowedGood first < bestowedGood second)
    : intellectMeasure first = intellectMeasure second ∧ bestowedGood first ≠ bestowedGood second := ⟨sameAct,Nat.ne_of_lt unequalGoods⟩

end Aquinas.Prima
