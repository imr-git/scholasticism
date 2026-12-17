import Scholasticism.Lombard.EqualityAndExclusionArguments
import Scholasticism.Aquinas.ACommonAccountOfIncommunicableSubjects

namespace Aquinas.Prima

/-- ST I. 31.1, arg. 1 Is every divine name substantial or relative. -/
theorem the_substantial_and_relative_name_tests_would_exclude_trinity_if_they_exhausted_all_licit_names
    (Kind : Type)
    (trinity : Kind)
    (substantial relative appliesSingly refers usable : Kind → Prop)
    (division : ∀ n, usable n → substantial n ∨ relative n)
    (perPerson : ∀ n, substantial n → appliesSingly n)
    (correlative : ∀ n, relative n → refers n)
    (termUse : ¬ appliesSingly trinity ∧ ¬ refers trinity)
    : (¬ substantial trinity ∧ ¬ relative trinity) ∧ ¬ usable trinity := by
  have ns : ¬ substantial trinity := fun h => termUse.1 (perPerson _ h)
  have nr : ¬ relative trinity := fun h => termUse.2 (correlative _ h)
  exact ⟨⟨ns,nr⟩,fun h => (division _ h).elim ns nr⟩

/-- ST I. 31.1, arg. 2 The lowest unity and the highest. -/
theorem lower_unity_of_a_collective_excludes_divine_use_only_if_multitude_forces_that_kind_of_unity
    (Kind : Type)
    (trinity : Kind)
    (marksMany collective : Kind → Prop)
    (unity : Kind → Nat)
    (low divine : Nat)
    (plural : marksMany trinity)
    (grouping : ∀ t, marksMany t → collective t)
    (weakest : ∀ t, collective t → unity t ≤ low)
    (contrast : low < divine)
    : collective trinity ∧ unity trinity < divine ∧ unity trinity ≠ divine := by
  have c := grouping _ plural
  have h := Nat.lt_of_le_of_lt (weakest _ c) contrast
  exact ⟨c,h,Nat.ne_of_lt h⟩

/-- ST I. 31.1, arg. 3 Does three imply triple. -/
theorem an_absolute_three_would_undo_divine_equality_if_it_required_a_triple_ratio_of_positive_magnitudes
    (n : Nat)
    (threePersons : Prop)
    (positive : 0 < n)
    (transfer : threePersons → n = 3 * n)
    : 3 * n ≠ n ∧ ¬ threePersons := by
  have ntr : 3 * n ≠ n := by omega
  exact ⟨ntr,fun t => ntr (transfer t).symm⟩

/-- ST I. 31.1, arg. 4 When the number is carried over to essential units. -/
theorem placing_the_count_on_essential_units_would_assign_a_distinct_nature_to_different_persons
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (persons : father ≠ son)
    (divine : nature father = nature son)
    : ¬ (∀ p q, nature p = nature q → p = q) ∧ ¬ (∀ p q, p ≠ q → nature p ≠ nature q) := ⟨Lombard.divine_nature_does_not_count_persons_as_individual_natures father son nature persons divine,fun h => h _ _ persons divine⟩

/-- ST I. 31.1, arg. 5 The proposed predication of the abstract term. -/
theorem uniform_transfer_from_an_abstract_divine_name_to_its_concrete_predicate_would_square_the_three
    (total : Nat)
    (abstractTransfer : Prop)
    (count : total = 3)
    (multiply : abstractTransfer → total = 3 * 3)
    : total ≠ 9 ∧ ¬ abstractTransfer := by
  have h : total ≠ 9 := by omega
  exact ⟨h,fun t => h (multiply t)⟩

/-- ST I. 31.1, s. c. The creed’s reciprocal formulas. -/
theorem the_two_orders_in_the_creed_refer_to_the_same_persons_and_one_essence
    (Person Kind : Type)
    (father son spirit : Person)
    (godhead : Kind)
    (nature : Person → Kind)
    (divine : Person → Prop)
    (persons : divine father ∧ divine son ∧ divine spirit)
    (unity : ∀ p, divine p → nature p = godhead)
    : (nature father = godhead ∧ nature son = godhead ∧ nature spirit = godhead) ∧ (∀ e, (∃ p, divine p ∧ nature p = e) ↔ e = godhead) := by
  refine ⟨⟨unity _ persons.1,unity _ persons.2.1,unity _ persons.2.2⟩,?_⟩
  intro e
  refine ⟨?_,?_⟩
  · rintro ⟨p,d,h⟩
    exact h.symm.trans (unity _ d)
  · rintro rfl
    exact ⟨father,persons.1,unity _ persons.1⟩

/-- ST I. 31.1, co. From an indefinite plurality to the three. -/
theorem the_order_of_origins_determines_which_third_person_completes_the_plurality
    (Kind : Type)
    (father son spirit : Kind)
    (personal paternal filial spirates proceeds : Kind → Prop)
    (coverage : ∀ p, personal p → paternal p ∨ filial p ∨ spirates p ∨ proceeds p)
    (first : ∀ p, paternal p → p = father)
    (second : ∀ p, filial p → p = son)
    (common : ∀ p, spirates p → p = father ∨ p = son)
    (endRole : ∀ p, proceeds p → p = spirit)
    (actual : personal father ∧ personal son ∧ personal spirit)
    (distinct : father ≠ son ∧ father ≠ spirit ∧ son ≠ spirit)
    : (∃ p q, personal p ∧ personal q ∧ p ≠ q) ∧ (∀ p, (personal p ∧ p ≠ father ∧ p ≠ son) ↔ p = spirit) := by
  have h := the_exhaustion_by_four_relations_with_common_spiration_leaves_no_fourth_person Kind father son spirit personal paternal filial spirates proceeds coverage first second common endRole actual distinct
  have t := trinity_adds_a_determinate_number_to_plurality Kind father son spirit personal actual h.2 (fun p d => (h.1 p).mp d)
  refine ⟨t.1,fun p => ⟨fun e => t.2 p e.1 e.2.1 e.2.2,?_⟩⟩
  rintro rfl
  exact ⟨actual.2.2,Ne.symm distinct.2.1,Ne.symm distinct.2.2⟩

/-- ST I. 31.1, ad 1 Etymology and proper use. -/
theorem an_etymology_of_three_in_one_does_not_make_the_name_of_the_three_true_of_each_member
    (Person Kind : Type)
    (father son : Person)
    (nature : Person → Kind)
    (divine : Person → Prop)
    (person : divine father ∧ divine son)
    (shared : nature father = nature son)
    (distinct : father ≠ son)
    : (divine father ∧ nature father = nature son) ∧ ¬ (∀ p, divine p → p = father) := ⟨⟨person.1,shared⟩,fun h => distinct ((h _ person.2).symm)⟩

/-- ST I. 31.1, ad 2 What a people and the Trinity have in common. -/
theorem a_people_and_the_three_share_the_condition_of_many_subjects_while_differing_in_the_ground_of_unity
    (Kind : Type)
    (people trinity : Kind)
    (many ordered oneEssence : Kind → Prop)
    (human : many people ∧ ordered people ∧ ¬ oneEssence people)
    (divine : many trinity ∧ ordered trinity ∧ oneEssence trinity)
    : (∃ x, many x ∧ ordered x ∧ oneEssence x) ∧ ¬ (∀ x, many x ∧ ordered x → oneEssence x) ∧ ¬ (∀ x, many x ∧ ordered x → ¬ oneEssence x) := ⟨⟨trinity,divine⟩,fun h => human.2.2 (h _ ⟨human.1,human.2.1⟩),fun h => h _ ⟨divine.1,divine.2.1⟩ divine.2.2⟩

/-- ST I. 31.1, ad 3 An absolute number and a comparison. -/
theorem a_cardinality_of_three_leaves_the_ratio_of_equal_positive_magnitudes_distinct_from_three_to_one
    (left right count : Nat)
    (positive : 0 < left)
    (equal : left = right)
    (cardinal : count = 3)
    : count = 3 ∧ 3 * left > right ∧ right ≠ 3 * left := by omega

/-- ST I. 31.1, ad 4 Two directions of being in. -/
theorem each_numbered_person_has_the_one_nature_and_each_realization_of_that_nature_is_among_the_numbered
    (Person Kind : Type)
    (father son spirit : Person)
    (godhead : Kind)
    (nature : Person → Kind)
    (divine : Person → Prop)
    (enumerated : ∀ p, divine p ↔ p = father ∨ p = son ∨ p = spirit)
    (borne : ∀ p, divine p ↔ nature p = godhead)
    : (∀ p, nature p = godhead ↔ p = father ∨ p = son ∨ p = spirit) ∧ nature father = nature spirit := by
  refine ⟨fun p => (borne p).symm.trans (enumerated p),?_⟩
  have f := (borne father).mp ((enumerated father).mpr (Or.inl rfl))
  have s := (borne spirit).mp ((enumerated spirit).mpr (Or.inr (Or.inr rfl)))
  exact f.trans s.symm

/-- ST I. 31.1, ad 5 Three subjects of what. -/
theorem three_subjects_of_godhead_and_three_subjects_each_counted_as_a_trinity_give_different_totals
    (subjectsOfDeity groups membersPerGroup : Nat)
    (divine : subjectsOfDeity = 3)
    (hypothetic : groups = subjectsOfDeity)
    (eachGroup : membersPerGroup = subjectsOfDeity)
    : groups * membersPerGroup = 9 ∧ subjectsOfDeity < groups * membersPerGroup := by simp_all

end Aquinas.Prima
