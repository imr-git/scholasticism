import Scholasticism.Aquinas.TheCrownAndTheCertaintyOfTheEnd

namespace Aquinas.Prima

/-- ST I. 23.7, arg. 1 Which number does Moses ask to increase?. -/
theorem adding_a_positive_number_to_the_same_population_increases_its_count
    (oldCount added newCount : Nat)
    (increase : 0 < added)
    (counting : newCount = oldCount + added)
    : oldCount < newCount ∧ oldCount ≠ newCount := by omega

/-- ST I. 23.7, arg. 2 The demand for a reason for this number. -/
theorem the_inference_from_no_assignable_reason_to_no_fixed_count_requires_assignability_to_the_inquirer
    (count : Nat)
    (fixed hasReason canAssign : Nat → Prop)
    (intelligibility : ∀ n, fixed n → hasReason n)
    (transparency : ∀ n, hasReason n → canAssign n)
    (beyondUs : ¬ canAssign count)
    : ¬ fixed count := fun h => beyondUs (transparency _ (intelligibility _ h))

/-- ST I. 23.7, arg. 3 The proposed analogy with natural success. -/
theorem a_fixed_count_cannot_entail_a_majority_of_the_saved_if_the_contrary_inequality_is_granted
    (saved lost : Nat)
    (fixed : Prop)
    (analogy : fixed → lost < saved)
    (reading : saved < lost)
    : ¬ fixed := fun h => Nat.lt_asymm (analogy h) reading

/-- ST I. 23.7, s. c. Augustine on the fixed number. -/
theorem a_count_neither_augmentable_nor_diminishable_has_one_value_across_the_compared_states
    (Kind : Type)
    (measure : Kind → Nat)
    (fixedCount : Nat)
    (noIncrease : ∀ s, ¬ fixedCount < measure s)
    (noDecrease : ∀ s, ¬ measure s < fixedCount)
    : ∀ s, measure s = fixedCount := by
  intro s
  have hi := noIncrease s
  have lo := noDecrease s
  omega

/-- ST I. 23.7, co. The difference between how many and who. -/
theorem personal_determination_fixes_the_count_although_a_cutoff_on_count_does_not_determine_each_person
    (Kind : Type)
    (elected included : Kind → Prop)
    (count : (Kind → Prop) → Nat)
    (person : Kind)
    (scope : ∀ x, elected x → included x)
    (converse : ∀ x, included x → elected x)
    (named : elected person)
    : count elected = count included ∧ included person := by
  have h := fixed_persons_determine_the_count Kind elected included count scope converse
  exact ⟨h.2,scope _ named⟩

/-- ST I. 23.7, co. A quota of one with two possible members. -/
theorem two_singleton_selections_can_have_identical_counts_and_different_members
    (Kind : Type)
    (first second : Kind)
    (count : (Kind → Prop) → Nat)
    (distinct : first ≠ second)
    (singletons : ∀ x, count (fun y => y = x) = 1)
    : count (fun y => y = first) = count (fun y => y = second) ∧ ¬ ((fun y => y = first) = (fun y => y = second)) := by
  refine ⟨(singletons first).trans (singletons second).symm,?_⟩
  intro same
  have opposite : (first = first) = (first = second) := congrFun same first
  exact distinct (opposite ▸ rfl)

/-- ST I. 23.7, co. The rooms, stones, oxen, and gnats. -/
theorem a_room_dimension_can_be_selected_principally_when_different_counts_of_stones_meet_the_same_dimension
    (pairs : Nat)
    (positive : 0 < pairs)
    : pairs + pairs = 2 * pairs ∧ pairs ≠ 2 * pairs := by omega

/-- ST I. 23.7, co. Three proposed totals and a liturgical reservation. -/
theorem the_three_proposed_angelic_computations_need_not_give_the_same_number
    (fallen faithful created : Nat)
    (fall : 0 < fallen)
    (composition : created = fallen + faithful)
    : fallen < fallen + created ∧ faithful < fallen + created := by omega

/-- ST I. 23.7, ad 1 Two distinct grounds of enrollment. -/
theorem increase_among_the_presently_just_does_not_increase_the_same_number_of_the_finally_elect
    (currentEarly currentLate finalEarly finalLate : Nat)
    (growing : currentEarly < currentLate)
    (abiding : finalEarly = finalLate)
    : ¬ (currentEarly = finalEarly ∧ currentLate = finalLate) := by omega

/-- ST I. 23.7, ad 2 A reason from the part’s proportion to the universe. -/
theorem a_determinate_whole_and_its_other_parts_can_single_out_one_number_for_the_remaining_part
    (total remainder a b : Nat)
    (firstFit : a + remainder = total)
    (secondFit : b + remainder = total)
    : a = b := by omega

/-- ST I. 23.7, ad 3 A comparison of two different goods. -/
theorem majority_in_daily_competence_is_compatible_with_a_minority_in_a_higher_attainment
    (total practical deep : Nat)
    (population : total = 10)
    (ordinary : practical = 8)
    (uncommon : deep = 2)
    : total - practical < practical ∧ deep < total - deep ∧ practical ≠ deep := by omega

end Aquinas.Prima
