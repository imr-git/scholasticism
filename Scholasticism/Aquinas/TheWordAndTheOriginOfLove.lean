import Scholasticism.Aquinas.LivingOriginAndTheGenerationOfTheWord

namespace Aquinas.Prima

/-- ST I. 27.3, arg. 1 The proposed regress. -/
theorem a_repeated_successor_rule_is_the_premise_needed_to_turn_two_processions_into_an_unbounded_series
    (attained : Nat → Prop)
    (ceiling : Nat)
    (secondStep : attained 1)
    (iteration : ∀ n, attained n → attained (n+1))
    (bounded : ∀ n, attained n → n ≤ ceiling)
    : False := by
  have beyond : ∀ n, attained (n+1) := by
    intro n
    induction n with
    | zero => exact secondStep
    | succ n ih => exact iteration _ ih
  have h := bounded (ceiling+1) (beyond ceiling)
  omega

/-- ST I. 27.3, arg. 2 One nature communicated. -/
theorem one_communicated_nature_determines_only_one_procession_if_the_nature_identifies_the_mode
    (Person Kind : Type)
    (generation love : Person)
    (communicated : Person → Kind)
    (divineNature : Kind)
    (shared : communicated generation = divineNature ∧ communicated love = divineNature)
    (uniqueMode : ∀ p q, communicated p = communicated q → p = q)
    : generation = love := uniqueMode _ _ (shared.1.trans shared.2.symm)

/-- ST I. 27.3, arg. 3 The reality called intellect and will. -/
theorem identity_of_the_underlying_faculty_identifies_two_processions_only_if_the_faculty_alone_indexes_them
    (Kind : Type)
    (intellect will word love : Kind)
    (modeFrom : Kind → Kind)
    (identity : intellect = will)
    (readings : modeFrom intellect = word ∧ modeFrom will = love)
    : word = love := readings.1.symm.trans ((congrArg modeFrom identity).trans readings.2)

/-- ST I. 27.3, s. c. Proceeding from the Father and another Paraclete. -/
theorem the_other_paraclete_and_the_son_provide_distinct_termini_for_proceeding
    (Person Kind : Type)
    (son spirit : Person)
    (word love : Kind)
    (terminus : Kind → Person)
    (proceeds : Kind → Prop)
    (origins : proceeds word ∧ proceeds love)
    (identities : terminus word = son ∧ terminus love = spirit)
    (another : son ≠ spirit)
    : (∃ p q, proceeds p ∧ proceeds q ∧ p ≠ q) ∧ terminus word ≠ terminus love := by
  have h := two_distinct_processions_from_distinct_termini Person Kind son spirit word love terminus proceeds origins.1 origins.2 identities.1 identities.2 another
  exact ⟨⟨_,_,h⟩,fun e => another (identities.1.symm.trans (e.trans identities.2))⟩

/-- ST I. 27.3, co. The presence of the beloved in the lover. -/
theorem an_object_can_be_present_as_conceived_and_as_loved_without_identifying_the_two_relations
    (Person Kind : Type)
    (knower : Person)
    (object : Kind)
    (conceived loved : Person → Kind → Prop)
    (apprehension : ∀ p g, loved p g → conceived p g)
    (witness : conceived knower object ∧ ¬ loved knower object)
    : (∀ p g, loved p g → conceived p g) ∧ ¬ (∀ p g, conceived p g → loved p g) := ⟨apprehension,fun r => witness.2 (r _ _ witness.1)⟩

/-- ST I. 27.3, ad 1 A process with a terminal mode. -/
theorem a_second_and_final_internal_mode_provides_a_finite_counterexample_to_the_regress_rule
    (admitted : Nat → Prop)
    (twoModes : ∀ n, admitted n ↔ n = 0 ∨ n = 1)
    : (admitted 0 ∧ admitted 1) ∧ ¬ (∀ n, admitted n → admitted (n+1)) := by
  have z := (twoModes 0).mpr (Or.inl rfl)
  have s := (twoModes 1).mpr (Or.inr rfl)
  refine ⟨⟨z,s⟩,?_⟩
  intro r
  have impossible := (twoModes 2).mp (r 1 s)
  omega

/-- ST I. 27.3, ad 2 What an internal procession communicates. -/
theorem two_personal_termini_can_receive_a_single_nature_so_that_the_nature_does_not_count_the_modes
    (Person Kind : Type)
    (word love : Person)
    (divineNature : Kind)
    (gives : Person → Kind)
    (immanent : Person → Prop)
    (origins : immanent word ∧ immanent love)
    (identity : ∀ p, immanent p → gives p = divineNature)
    (distinct : word ≠ love)
    : gives word = gives love ∧ ¬ (∀ p q, gives p = gives q → p = q) := by
  have h := (identity _ origins.1).trans (identity _ origins.2).symm
  exact ⟨h,fun r => distinct (r _ _ h)⟩

/-- ST I. 27.3, ad 3 The priority of conception. -/
theorem an_asymmetric_order_between_conceiving_and_loving_distinguishes_the_modes_without_requiring_distinct_substances
    (Person Kind : Type)
    (word love : Kind)
    (substance : Kind → Person)
    (presupposes : Kind → Kind → Prop)
    (order : presupposes love word)
    (irreflexive : ∀ m, ¬ presupposes m m)
    (unity : substance word = substance love)
    : word ≠ love ∧ substance word = substance love ∧ ¬ (∀ p q, substance p = substance q → p = q) := by
  have n : word ≠ love := fun e => irreflexive _ (e ▸ order)
  exact ⟨n,unity,fun r => n (r _ _ unity)⟩

end Aquinas.Prima
