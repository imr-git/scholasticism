import Scholasticism.Aquinas.TheOrderChosenAndTheOrdersWithinPower

namespace Aquinas.Prima

/-- ST I. 25.6, arg. 1 From the agent to the product. -/
theorem maximal_wisdom_in_making_fixes_the_quality_of_every_effect_only_if_better_products_require_better_making
    (Kind : Type)
    (actual : Kind)
    (productWisdom quality : Kind → Nat)
    (possible : Kind → Prop)
    (highest : ∀ x, possible x → productWisdom x ≤ productWisdom actual)
    (transfer : ∀ x, quality actual < quality x → productWisdom actual < productWisdom x)
    : ¬ (∃ x, possible x ∧ quality actual < quality x) := by
  rintro ⟨w,h,g⟩
  exact Nat.not_le_of_lt (transfer _ g) (highest _ h)

/-- ST I. 25.6, arg. 2 When withholding would imply envy. -/
theorem augustines_argument_for_the_equal_son_restricts_created_improvements_only_under_an_extra_principle_about_withholding
    (Kind : Type)
    (couldGive refuses envious equal : Prop)
    (improvement made : Kind → Prop)
    (shortfall : ¬ equal → ¬ couldGive ∨ refuses)
    (almighty : couldGive)
    (motive : refuses → envious)
    (good : ¬ envious)
    (extension : ∀ w, improvement w → (¬ made w) → envious)
    : equal ∧ ¬ (∃ w, improvement w ∧ ¬ made w) := by
  have son := Lombard.unequal_generation_would_imply_weakness_or_envy couldGive refuses envious equal shortfall almighty motive good
  exact ⟨son,fun ex => by obtain ⟨w,i,n⟩ := ex; exact good (extension w i n)⟩

/-- ST I. 25.6, arg. 3 The ordered beauty of creation. -/
theorem the_goodness_of_the_whole_excludes_any_better_possible_whole_only_if_very_good_means_absolutely_maximal
    (Kind : Type)
    (cosmos : Kind)
    (beautiful veryGood possible : Kind → Prop)
    (goodness : Kind → Nat)
    (order : beautiful cosmos)
    (judgment : ∀ u, beautiful u → veryGood u)
    (maximalReading : ∀ u v, veryGood u → possible v → goodness v ≤ goodness u)
    : veryGood cosmos ∧ ¬ (∃ v, possible v ∧ goodness cosmos < goodness v) := by
  have g := judgment _ order
  exact ⟨g,fun ex => by obtain ⟨v,p,h⟩ := ex; exact Nat.not_le_of_lt h (maximalReading _ _ g p)⟩

/-- ST I. 25.6, arg. 4 Three apparently supreme goods. -/
theorem one_creature_unsurpassable_under_a_stated_respect_refutes_improvement_of_every_creature_under_that_respect
    (Kind : Type)
    (christHumanity : Kind)
    (created better : Kind → Prop)
    (creature : created christHumanity)
    (supreme : ¬ better christHumanity)
    : ¬ (∀ x, created x → better x) := fun r => supreme (r _ creature)

/-- ST I. 25.6, s. c. Beyond asking and thinking. -/
theorem a_work_beyond_what_we_ask_supplies_a_counterinstance_to_the_bound_of_human_request_and_conception
    (Kind : Type)
    (good : Kind)
    (possible withinRequest withinConception : Kind → Prop)
    (abundance : possible good ∧ ¬ withinRequest good ∧ ¬ withinConception good)
    : ¬ (∀ x, possible x → withinRequest x) ∧ ¬ (∀ x, possible x → withinConception x) := ⟨fun r => abundance.2.1 (r _ abundance.1),fun r => abundance.2.2 (r _ abundance.1)⟩

/-- ST I. 25.6, co. The number four and substantial difference. -/
theorem four_plus_one_is_a_greater_number_but_no_greater_number_preserves_the_identity_of_four
    (n : Nat)
    (remainsFour : n = 4)
    : (n < n + 1) ∧ ¬ (4 < n) ∧ 4 + 1 ≠ n := by omega

/-- ST I. 25.6, co. Perfection added to an existing nature. -/
theorem an_enlarged_created_capacity_can_receive_a_higher_good_whose_acquisition_does_not_redefine_the_person
    (Kind : Type)
    (former enlarged wisdom : Kind)
    (admits : Kind → Kind → Prop)
    (possible : Kind → Prop)
    (species : Kind → Kind)
    (limited : ¬ admits former wisdom)
    (enlargedCapacity : admits enlarged wisdom)
    (gift : possible enlarged)
    (sameNature : species former = species enlarged)
    : (∃ c, possible c ∧ admits c wisdom) ∧ former ≠ enlarged ∧ species former = species enlarged := by
  have h := Lombard.enlarging_created_capacity_can_improve_the_created_effect former enlarged wisdom admits possible limited enlargedCapacity gift
  exact ⟨h.1,h.2,sameNature⟩

/-- ST I. 25.6, ad 1 Three readings of better. -/
theorem equal_wisdom_in_the_act_is_compatible_with_greater_accidental_goodness_in_its_product
    (Kind : Type)
    (first second : Kind)
    (wisdom quality : Kind → Nat)
    (nature : Kind → Kind)
    (equalAgency : wisdom first = wisdom second)
    (improvement : quality first < quality second)
    (stable : nature first = nature second)
    : nature first = nature second ∧ first ≠ second ∧ ¬ (∀ a c, quality a < quality c → wisdom a < wisdom c) := by
  refine ⟨stable,?_,?_⟩
  · intro e
    subst second
    exact Nat.lt_irrefl _ improvement
  · intro r
    have h := r _ _ improvement
    rw [equalAgency] at h
    exact Nat.lt_irrefl _ h

/-- ST I. 25.6, ad 2 Two different titles to a perfection. -/
theorem the_reason_for_equality_in_perfect_filiation_does_not_supply_a_debt_of_increase_to_every_created_work
    (Kind : Type)
    (son creature : Kind)
    (perfectSon equalToFather canReceiveMore dueMore : Kind → Prop)
    (filiation : perfectSon son)
    (filialTitle : ∀ s, perfectSon s → equalToFather s)
    (capacity : canReceiveMore creature)
    (freeGift : ¬ dueMore creature)
    : equalToFather son ∧ ¬ (∀ x, canReceiveMore x → dueMore x) := ⟨filialTitle _ filiation,fun r => freeGift (r _ capacity)⟩

/-- ST I. 25.6, ad 3 A single string and the proportion of the whole. -/
theorem tightening_one_string_can_destroy_a_ratio_without_ruling_out_a_finer_order_for_another_ensemble
    (low high otherLow otherHigh : Nat)
    (tuned : high = 2 * low)
    (differentEnsemble : low < otherLow)
    (newOrder : otherHigh = 2 * otherLow)
    : high + 1 ≠ 2 * low ∧ otherHigh = 2 * otherLow ∧ high < otherHigh := by omega

/-- ST I. 25.6, ad 4 Union, enjoyment, and maternity. -/
theorem the_three_dignities_are_unsurpassable_by_reason_of_their_common_terminus
    (Kind : Type)
    (humanity beatitude mary god : Kind)
    (terminus : Kind → Kind)
    (ranksAbove dignityAbove : Kind → Kind → Prop)
    (relations : terminus humanity = god ∧ terminus beatitude = god ∧ terminus mary = god)
    (highest : ∀ x, ¬ ranksAbove x god)
    (measure : ∀ x y, dignityAbove x y → ranksAbove (terminus x) (terminus y))
    : (∀ x, ¬ dignityAbove x humanity) ∧ (∀ x, ¬ dignityAbove x beatitude) ∧ (∀ x, ¬ dignityAbove x mary) := by
  have bound : ∀ y, terminus y = god → ∀ x, ¬ dignityAbove x y := by
    intro y same x greater
    have h := measure _ _ greater
    rw [same] at h
    exact highest _ h
  exact ⟨bound _ relations.1,bound _ relations.2.1,bound _ relations.2.2⟩

end Aquinas.Prima
