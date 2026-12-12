import Scholasticism.Aquinas.OneDirectionForDifferentMovementsAndOpposedMeans

namespace Aquinas.Prima

/-- ST I. 103.4, arg. 1 The order of the army as a single good. -/
theorem one_order_in_an_army_does_not_collapse_the_ordered_effects_into_a_single_effect
    (Effect Goal : Type)
    (preservation movement : Effect)
    (aim : Effect → Goal)
    (distinction : preservation ≠ movement)
    (unity : aim preservation = aim movement)
    : (∃ x y, x ≠ y ∧ aim x = aim y) ∧ ¬ (∀ x y, aim x = aim y → x = y) := by
  exact ⟨⟨preservation,movement,distinction,unity⟩,fun all => distinction (all _ _ unity)⟩

/-- ST I. 103.4, arg. 2 How the objection counts from one. -/
theorem two_distinct_effects_can_be_traced_to_one_governor_if_the_governors_unity_is_counted_at_the_source
    (Effect Agent : Type)
    (keeps moves : Effect)
    (cause : Effect → Agent)
    (distinct : keeps ≠ moves)
    (single : cause keeps = cause moves)
    : (∃ x y, cause x = cause y ∧ x ≠ y) ∧ ¬ (∀ x y, cause x = cause y → x = y) := by
  exact ⟨⟨keeps,moves,single,distinct⟩,fun all => distinct (all _ _ single)⟩

/-- ST I. 103.4, arg. 3 Two kinds and no fixed bound on instances. -/
theorem the_number_of_individual_instances_can_exceed_any_given_finite_bound_in_a_family_which_still_has_only_two_kinds
    (n : Nat)
    : 2*n ≠ 2*n + 1 ∧ 2*n % 2 = 0 ∧ (2*n+1) % 2 = 1 ∧ n ≤ 2*n := by omega

/-- ST I. 103.4, s. c. Dionysius and the recipient of filling. -/
theorem the_reading_that_deity_fills_its_effects_with_itself_has_a_different_recipient_from_the_reading_that_it_fills_itself
    (Being : Type)
    (god creature : Being)
    (fills : Being → Being → Prop)
    (different : god ≠ creature)
    (communicative : fills god creature)
    : (∃ x, fills god x ∧ x ≠ god) ∧ ¬ (∀ x, fills god x → x = god) := by
  exact ⟨⟨creature,communicative,different.symm⟩,fun all => different (all _ communicative).symm⟩

/-- ST I. 103.4, co. Being good and causing good. -/
theorem being_good_and_moving_another_to_good_give_two_distinct_respects_of_likeness_under_one_end
    (Being : Type)
    (agent neighbor : Being)
    (kept shares likeGood likeCause : Being → Prop)
    (movesGood : Being → Being → Prop)
    (preserved : kept agent)
    (action : movesGood agent neighbor)
    (good : ∀ p, kept p → likeGood p)
    (communicates : ∀ p q, movesGood p q → shares p)
    (giving : ∀ p, shares p → likeCause p)
    (separate : agent ≠ neighbor)
    : (likeGood agent ∧ likeCause agent) ∧ (∃ q, q ≠ agent ∧ movesGood agent q) := by
  have h := conservation_and_communication_of_goodness_are_distinct_effects Being agent neighbor kept shares likeGood likeCause movesGood preserved action good communicates giving
  exact ⟨h,⟨neighbor,separate.symm,action⟩⟩

/-- ST I. 103.4, co. Three levels of counting. -/
theorem two_general_means_and_a_single_end_can_be_distinguished_at_once_without_choosing_a_number_for_particular_governed_events
    (Effect Kind Goal : Type)
    (preserved moved : Effect)
    (preservation movement : Kind)
    (kindOf : Effect → Kind)
    (endOf : Kind → Goal)
    (first : kindOf preserved = preservation)
    (second : kindOf moved = movement)
    (twoWays : preservation ≠ movement)
    (oneEnd : endOf preservation = endOf movement)
    : preserved ≠ moved ∧ kindOf preserved ≠ kindOf moved ∧ endOf (kindOf preserved) = endOf (kindOf moved) := by
  have n : kindOf preserved ≠ kindOf moved := fun e => twoWays (first.symm.trans (e.trans second))
  exact ⟨fun e => n (congrArg kindOf e),n,(congrArg endOf first).trans (oneEnd.trans (congrArg endOf second).symm)⟩

/-- ST I. 103.4, ad 1 Two relations in one order. -/
theorem ranking_in_goodness_and_movement_by_another_are_distinct_relations_inside_the_order_of_the_universe
    (Being : Type)
    (higher lower : Being)
    (rank : Being → Nat)
    (moves : Being → Being → Prop)
    (difference : rank lower < rank higher)
    (action : moves higher lower)
    : higher ≠ lower ∧ (∃ x y, rank y < rank x ∧ moves x y) ∧ ¬ (rank higher < rank lower) := by
  exact ⟨fun e => (Nat.lt_irrefl _) (e ▸ difference),⟨higher,lower,difference,action⟩,Nat.lt_asymm difference⟩

end Aquinas.Prima
