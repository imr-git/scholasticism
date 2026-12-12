import Scholasticism.Aquinas.TheReachOfCommandAndTheUseOfCreatedThings

namespace Aquinas.Prima

/-- ST I. 96.3, arg. 1 Which equality does Gregory affirm?. -/
theorem freedom_from_punitive_superiority_is_compatible_with_a_difference_of_age_between_innocent_people
    (Human : Type)
    (parent child : Human)
    (age : Human → Nat)
    (guilty liable : Human → Prop)
    (upright : ¬ guilty parent ∧ ¬ guilty child)
    (justice : ∀ x, liable x → guilty x)
    (births : age child < age parent)
    : (¬ liable child ∧ ¬ liable parent) ∧ age child ≠ age parent ∧ ¬ (∀ x y, ¬ guilty x → ¬ guilty y → age x = age y) := by
  have different := Nat.ne_of_lt births
  exact ⟨⟨fun h => upright.2 (justice _ h),fun h => upright.1 (justice _ h)⟩,different,fun all => different (all _ _ upright.2 upright.1)⟩

/-- ST I. 96.3, arg. 2 The direction of the maxim in Sirach. -/
theorem sirachs_link_between_likeness_and_love_does_not_make_like_degree_a_necessary_condition_of_loving
    (Human : Type)
    (father child : Human)
    (alike loves : Human → Human → Prop)
    (maxim : ∀ x y, alike x y → loves x y)
    (family : loves father child ∧ loves child father)
    (different : ¬ alike father child)
    : (∀ x y, alike x y → loves x y) ∧ (loves father child ∧ loves child father) ∧ ¬ (∀ x y, loves x y → alike x y) := by
  exact ⟨maxim,family,fun all => different (all _ _ family.1)⟩

/-- ST I. 96.3, arg. 3 The missing premise about causes. -/
theorem eliminating_punishment_and_defect_eliminates_all_inequality_only_if_the_two_causes_exhaust_its_possibilities
    (Difference : Type)
    (gift : Difference)
    (occurs penal defective generous : Difference → Prop)
    (bestowal : generous gift ∧ ¬ penal gift ∧ ¬ defective gift)
    (effect : ∀ d, generous d → occurs d)
    : (occurs gift ∧ ¬ penal gift ∧ ¬ defective gift) ∧ ¬ (∀ d, occurs d → (penal d ∨ defective d)) := by
  have h := effect _ bestowal.1
  exact ⟨⟨h,bestowal.2⟩,fun all => (all _ h).elim bestowal.2.1 bestowal.2.2⟩

/-- ST I. 96.3, s. c. The definition of order. -/
theorem a_definition_of_order_which_assigns_a_place_to_equals_and_unequals_needs_a_further_premise_to_require_unequal_members
    (Individual Place : Type)
    (first second : Individual)
    (assigned proper : Individual → Place)
    (rank : Individual → Nat)
    (assignment : ∀ x, assigned x = proper x)
    (equalRank : rank first = rank second)
    (differentPlace : assigned first ≠ assigned second)
    : (assigned first = proper first ∧ assigned second = proper second) ∧ (first ≠ second ∧ rank first = rank second) ∧ ¬ (∀ x y, assigned x ≠ assigned y → rank x ≠ rank y) := by
  exact ⟨⟨assignment _,assignment _⟩,⟨fun e => differentPlace (congrArg assigned e),equalRank⟩,fun all => all _ _ differentPlace equalRank⟩

/-- ST I. 96.3, co. Natural differences in the first society. -/
theorem successive_births_suffice_for_distinct_bodily_stages_in_people_who_are_both_wholly_sound
    (Human Phase : Type)
    (child adult : Human)
    (stage : Human → Phase)
    (sound : Human → Prop)
    (both : sound child ∧ sound adult)
    (stages : stage child ≠ stage adult)
    : (∃ x y, sound x ∧ sound y ∧ x ≠ y) ∧ ¬ (∀ x y, sound x → sound y → stage x = stage y) := by
  have h := natural_variation_is_compatible_with_original_integrity Human Phase child adult stage sound both stages
  exact ⟨h,fun all => stages (all _ _ both.1 both.2)⟩

/-- ST I. 96.3, co. Free application and progress. -/
theorem unequal_attention_can_yield_unequal_progress_without_either_learner_falling_below_the_required_measure
    (Human : Type)
    (first second : Human)
    (attention progress : Human → Nat)
    (due : Nat)
    (choices : attention first < attention second)
    (growth : ∀ x y, attention x < attention y → progress x < progress y)
    (sound : due ≤ progress first)
    : progress first < progress second ∧ due ≤ progress first ∧ due ≤ progress second := by
  have more := growth _ _ choices
  exact ⟨more,sound,Nat.le_trans sound (Nat.le_of_lt more)⟩

/-- ST I. 96.3, ad 1 The office of correction. -/
theorem gregorys_rule_quantifies_over_the_fault_which_licenses_coercion_while_leaving_other_differences_in_place
    (Human : Type)
    (parent child : Human)
    (age : Human → Nat)
    (guilty liable : Human → Prop)
    (upright : ¬ guilty parent ∧ ¬ guilty child)
    (justice : ∀ x, liable x → guilty x)
    (births : age child < age parent)
    : ¬ liable parent ∧ ¬ liable child ∧ ¬ (∀ x y, ¬ guilty x → ¬ guilty y → age x = age y) := by
  have h := freedom_from_punitive_superiority_is_compatible_with_a_difference_of_age_between_innocent_people Human parent child age guilty liable upright justice births
  exact ⟨h.1.2,h.1.1,h.2.2⟩

/-- ST I. 96.3, ad 2 Three comparisons of affection. -/
theorem greater_paternal_love_than_fraternal_love_can_coexist_with_a_lesser_return_from_the_child
    (parentToChild childToParent brotherToBrother returnOfBrother : Nat)
    (intensity : brotherToBrother < parentToChild)
    (asymmetry : childToParent < parentToChild)
    (equality : brotherToBrother = returnOfBrother)
    : (brotherToBrother = returnOfBrother ∧ childToParent ≠ parentToChild) ∧ brotherToBrother < parentToChild ∧ ¬ (parentToChild ≤ brotherToBrother) := by
  exact ⟨⟨equality,Nat.ne_of_lt asymmetry⟩,intensity,Nat.not_le_of_gt intensity⟩

/-- ST I. 96.3, ad 3 Disparity and deprivation. -/
theorem a_higher_gift_can_vary_the_order_of_recipients_without_either_being_punished_or_lacking_a_due_perfection
    (lesser greater threshold : Nat)
    (punishedLesser punishedGreater : Prop)
    (measures : threshold ≤ lesser ∧ lesser < greater)
    (innocent : ¬ punishedLesser ∧ ¬ punishedGreater)
    : (threshold ≤ lesser ∧ threshold ≤ greater) ∧ lesser ≠ greater ∧ ¬ punishedLesser ∧ ¬ punishedGreater := by
  exact ⟨⟨measures.1,Nat.le_trans measures.1 (Nat.le_of_lt measures.2)⟩,Nat.ne_of_lt measures.2,innocent⟩

end Aquinas.Prima
