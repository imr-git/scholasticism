import Scholasticism.Aquinas.TheGoodSubjectAndTheGoodOfWhichItIsDeprived

namespace Aquinas.Prima

/-- ST I. 48.4, arg. 1 The quantifier in total loss. -/
theorem an_opposite_excludes_the_good_to_which_it_is_opposed_but_needs_a_universal_opposition_to_exclude_every_good
    (Kind : Type)
    (sight nature : Kind)
    (good present opposes : Kind → Prop)
    (instances : (good sight ∧ opposes sight) ∧ (good nature ∧ present nature))
    (excludes : ∀ x, opposes x → ¬ present x)
    : (¬ present sight ∧ present nature) ∧ ¬ (∀ x, good x → opposes x) := by
  have dark := excludes _ instances.1.2
  exact ⟨⟨dark,instances.2.2⟩,fun rule => excludes _ (rule _ instances.2.1) instances.2.2⟩

/-- ST I. 48.4, arg. 2 The proposed uniform effect of corruption. -/
theorem harm_to_one_good_implies_equal_harm_to_all_only_if_goodness_fixes_susceptibility_to_that_harm
    (Kind : Type)
    (faculty bearer : Kind)
    (good lost : Kind → Prop)
    (targets : (good faculty ∧ lost faculty) ∧ (good bearer ∧ ¬ lost bearer))
    : faculty ≠ bearer ∧ ¬ (∀ x y, good x → good y → lost x → lost y) := by
  have d : faculty ≠ bearer := fun e => targets.2.2 (e ▸ targets.1.2)
  exact ⟨d,fun h => targets.2.2 (h _ _ targets.1.1 targets.2.1 targets.1.2)⟩

/-- ST I. 48.4, arg. 3 Which repeated subtractions exhaust a finite quantity. -/
theorem a_finite_stock_cannot_lose_at_least_one_fixed_unit_at_every_stage_forever
    (stock : Nat → Nat)
    : ¬ (∀ n, stock (n + 1) + 1 ≤ stock n) := by
  intro spent
  have bound (n : Nat) : stock n + n ≤ stock 0 := by
    induction n with
    | zero => simp
    | succ n ih => have h := spent n; change stock (n + 1) + (n + 1) ≤ stock 0; omega
  have impossible := bound (stock 0 + 1)
  omega

/-- ST I. 48.4, s. c. Augustine’s limiting case. -/
theorem once_the_subject_of_corruption_is_wholly_gone_there_is_no_remaining_corruption_of_that_subject
    (Person Kind : Type)
    (creature : Person)
    (last : Kind)
    (existsAt corruptAt : Person → Kind → Prop)
    (endOfSubject : ¬ existsAt creature last)
    (needsBearer : ∀ p t, corruptAt p t → existsAt p t)
    : ¬ corruptAt creature last ∧ ¬ (∃ p t, corruptAt p t ∧ ¬ existsAt p t) := ⟨fun h => endOfSubject (needsBearer _ _ h),fun ⟨p,t,h,no⟩ => no (needsBearer p t h)⟩

/-- ST I. 48.4, co. The three goods in one patient. -/
theorem the_opposed_act_the_substance_and_its_aptitude_are_three_distinct_targets_of_loss
    (Kind : Type)
    (light air aptitude : Kind)
    (before after : Kind → Nat)
    (first : 0 < before light ∧ after light = 0)
    (subject : before air = after air ∧ 0 < after air)
    (middle : 0 < after aptitude ∧ after aptitude < before aptitude)
    : (light ≠ air ∧ light ≠ aptitude) ∧ air ≠ aptitude := by
  constructor
  · constructor
    · intro e; subst air; omega
    · intro e; subst aptitude; omega
  · intro e; subst aptitude; omega

/-- ST I. 48.4, co. Cold, damp and successive screens. -/
theorem a_bound_on_the_strength_of_an_obstruction_and_unboundedly_many_obstructions_require_different_accounts
    (rooted : Nat → Prop)
    (subject : ∀ n, rooted n)
    : (∀ n, rooted n ∧ (∃ m, n < m ∧ rooted m)) ∧ ¬ (∃ k, ∀ m, rooted m → m ≤ k) := by
  constructor
  · intro n; exact ⟨subject n,⟨n+1,Nat.lt_succ_self n,subject _⟩⟩
  · rintro ⟨k,maximum⟩; have h := maximum (k+1) (subject _); omega

/-- ST I. 48.4, co. Isaiah on sin as an obstacle. -/
theorem successive_obstacles_to_receiving_grace_do_not_remove_the_souls_natural_capacity_while_its_subject_remains
    (Person Kind : Type)
    (soul : Person)
    (now : Kind)
    (rational receptive obstructed inGrace : Person → Kind → Prop)
    (remains : ∀ t, rational soul t)
    (root : ∀ p t, rational p t → receptive p t)
    (obstacle : obstructed soul now ∧ ¬ inGrace soul now)
    : (∀ t, receptive soul t) ∧ ((obstructed soul now ∧ receptive soul now) ∧ ¬ (∀ p t, receptive p t → inGrace p t)) := by
  have ability (t : Kind) := root _ t (remains t)
  exact ⟨ability,⟨obstacle.1,ability now⟩,fun h => obstacle.2 (h _ _ (ability now))⟩

/-- ST I. 48.4, ad 1 What the contrary expels. -/
theorem destroying_the_opposed_perfection_leaves_open_the_survival_of_another_good_of_the_same_bearer
    (Kind : Type)
    (sight life : Kind)
    (good held : Kind → Prop)
    (opposite : good sight ∧ ¬ held sight)
    (remainder : good life ∧ held life)
    : (∃ x, good x ∧ ¬ held x) ∧ ¬ (∀ x, good x → ¬ held x) := ⟨⟨sight,opposite⟩,fun h => h _ remainder.1 remainder.2⟩

/-- ST I. 48.4, ad 2 The aptitude relative to its two terms. -/
theorem one_aptitude_can_remain_as_rooted_in_its_subject_and_diminish_in_relation_to_its_act
    (Kind : Type)
    (capacity : Kind)
    (rooted exercised impeded : Kind → Prop)
    (basis : rooted capacity)
    (obstacle : impeded capacity)
    (inhibits : ∀ x, impeded x → ¬ exercised x)
    : (rooted capacity ∧ ¬ exercised capacity) ∧ ¬ (∀ x, rooted x → exercised x) := by
  have no := inhibits _ obstacle
  exact ⟨⟨basis,no⟩,fun rule => no (rule _ basis)⟩

/-- ST I. 48.4, ad 3 Half of a half and an equally heavy second injury. -/
theorem halving_makes_each_successive_positive_cut_smaller_which_is_not_required_of_successive_faults
    (firstCut secondCut laterFault earlierFault : Nat)
    (halving : firstCut = secondCut + secondCut)
    (positive : 0 < secondCut)
    (offenses : earlierFault ≤ laterFault)
    : secondCut < firstCut ∧ ¬ (firstCut = earlierFault ∧ secondCut = laterFault) := by omega

end Aquinas.Prima
