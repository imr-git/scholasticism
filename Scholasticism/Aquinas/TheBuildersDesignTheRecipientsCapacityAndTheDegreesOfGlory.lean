import Scholasticism.Aquinas.OneMeritoriousActAndTheSuccessionOfAngelicOperations

namespace Aquinas.Prima

/-- ST I. 62.6, arg. 1 What follows from a free gift?. -/
theorem a_gift_chosen_freely_can_follow_a_natural_ranking_in_the_actual_order_even_when_another_allocation_was_possible
    (Person Kind : Type)
    (lower higher : Person)
    (actual alternative : Kind)
    (ability : Person → Nat)
    (grant : Kind → Person → Nat)
    (natures : ability lower < ability higher)
    (first : grant actual lower < grant actual higher)
    (second : grant alternative higher < grant alternative lower)
    : (ability lower < ability higher ∧ grant actual lower < grant actual higher) ∧ actual ≠ alternative ∧ ¬ (∀ p, grant p lower < grant p higher) := by
  exact ⟨⟨natures,first⟩,fun e => (Nat.lt_asymm (e ▸ first) second),fun h => Nat.lt_asymm (h alternative) second⟩

/-- ST I. 62.6, arg. 2 What does Romans 11 exclude?. -/
theorem pauls_exclusion_of_work_as_the_price_of_grace_would_exclude_natural_rank_only_if_rank_were_the_same_kind_of_preceding_claim
    (Kind : Type)
    (work nature : Kind)
    (countsAsWorkGround groundOfGift : Kind → Prop)
    (near : countsAsWorkGround work)
    (paul : ∀ c, countsAsWorkGround c → ¬ groundOfGift c)
    (transfer : groundOfGift nature → groundOfGift work)
    : ¬ groundOfGift work ∧ ¬ groundOfGift nature := by
  have p := paul _ near
  exact ⟨p,fun n => p (transfer n)⟩

/-- ST I. 62.6, arg. 3 Can the human case settle the angelic case?. -/
theorem one_shared_end_requires_the_same_relation_between_natural_rank_and_grace_only_under_a_uniformity_premise_about_recipients
    (Kind : Type)
    (humans angels : Kind)
    (finalGood : Kind → Kind)
    (followsNaturalRank : Kind → Prop)
    (common : finalGood humans = finalGood angels)
    (humanCase : ¬ followsNaturalRank humans)
    (transfer : ∀ x y, finalGood x = finalGood y → followsNaturalRank y → followsNaturalRank x)
    : ¬ followsNaturalRank angels ∧ ¬ followsNaturalRank humans := by
  exact ⟨fun a => humanCase (transfer _ _ common a),humanCase⟩

/-- ST I. 62.6, s. c. The two comparisons in Lombard’s text. -/
theorem the_masters_two_comparisons_place_the_more_acute_angel_higher_in_grace_while_the_lesser_angel_still_has_real_natural_knowledge
    (Person : Type)
    (lower higher : Person)
    (spiritual immortal : Person → Prop)
    (subtlety acuity graceRank : Person → Nat)
    (common : ∀ a, spiritual a ∧ immortal a)
    (knows : 0 < acuity lower)
    (abilities : acuity lower < acuity higher)
    (subtle : subtlety lower < subtlety higher)
    (gifts : ∀ x y, subtlety x < subtlety y → acuity x < acuity y → graceRank x < graceRank y)
    : ((spiritual lower ∧ immortal lower) ∧ (spiritual higher ∧ immortal higher)) ∧ acuity lower ≠ 0 ∧ graceRank lower < graceRank higher := by
  have n := Lombard.AngelicNatureAndFault.shared_angelic_endowments_allow_unequal_acuity_without_ignorance lower higher spiritual immortal acuity common knows abilities
  exact ⟨⟨n.1,n.2.1⟩,n.2.2.1,gifts _ _ subtle abilities⟩

/-- ST I. 62.6, s. c. Where the Summa ends its quotation. -/
theorem lombards_apportionment_orders_the_dignity_of_the_two_recipient_groups_while_aquinass_quotation_ends_with_their_gifts
    (Person Kind : Type)
    (lower higher : Person)
    (subtlety acuity dignity : Person → Nat)
    (allotted : Person → Kind)
    (measure : Kind → Nat)
    (naturals : subtlety lower < subtlety higher ∧ acuity lower < acuity higher)
    (ordering : ∀ x y, subtlety x < subtlety y → acuity x < acuity y → measure (allotted x) < measure (allotted y))
    (offices : ∀ x y, measure (allotted x) < measure (allotted y) → dignity x < dignity y)
    : (allotted lower ≠ allotted higher ∧ ¬ dignity higher < dignity lower) ∧ (measure (allotted lower) < measure (allotted higher) ∧ dignity lower < dignity higher) := by
  have h := Lombard.the_two_orders_of_angelic_rank_follow_the_apportionment_of_gifts_in_the_masters_comparison lower higher subtlety acuity allotted measure dignity naturals ordering offices
  exact ⟨h.2,h.1⟩

/-- ST I. 62.6, co. The builder’s prepared stones. -/
theorem stones_differently_prepared_for_one_house_can_show_an_order_of_intended_offices_without_earning_their_stations
    (Person : Type)
    (modest fine : Person)
    (finish station : Person → Nat)
    (meritedPosition : Person → Prop)
    (preparation : finish modest < finish fine)
    (plan : ∀ x y, finish x < finish y → station x < station y)
    (material : ¬ meritedPosition fine)
    : (finish modest < finish fine ∧ station modest < station fine) ∧ ¬ (∀ x y, station x < station y → meritedPosition y) := by
  have s := plan _ _ preparation
  exact ⟨⟨preparation,s⟩,fun f => material (f _ _ s)⟩

/-- ST I. 62.6, co. The argument from the recipient. -/
theorem unimpeded_full_use_of_unequal_capacity_propagates_a_strict_comparison_through_conversion_to_grace_and_glory
    (Person : Type)
    (lower higher : Person)
    (capacity converts moreGrace moreGlory : Person → Person → Prop)
    (natures : capacity higher lower)
    (unimpeded : ∀ x y, capacity x y → converts x y)
    (measureGrace : ∀ x y, converts x y → moreGrace x y)
    (measureGlory : ∀ x y, converts x y → moreGlory x y)
    : converts higher lower ∧ moreGrace higher lower ∧ moreGlory higher lower := by
  have h := different_capacities_and_degrees_of_glory Person capacity converts moreGrace moreGlory unimpeded measureGrace measureGlory higher lower natures
  exact ⟨unimpeded _ _ natures,h⟩

/-- ST I. 62.6, ad 1 The source of both degrees. -/
theorem a_single_giver_can_freely_assign_both_the_capacity_and_its_fitting_gift_in_the_same_order
    (Person : Type)
    (lower higher : Person)
    (endowed allotted : Person → Nat)
    (givesCapacity givesGrace : Person → Prop)
    (subjects : givesCapacity lower ∧ givesCapacity higher)
    (grants : ∀ x, givesCapacity x → givesGrace x)
    (rank : endowed lower < endowed higher)
    (ordination : ∀ x y, endowed x < endowed y → allotted x < allotted y)
    : (givesGrace lower ∧ givesGrace higher) ∧ allotted lower < allotted higher := by
  exact ⟨⟨grants _ subjects.1,grants _ subjects.2⟩,ordination _ _ rank⟩

/-- ST I. 62.6, ad 2 Who gives the recipient’s capacity?. -/
theorem a_directly_given_capacity_can_serve_in_the_order_of_bestowal_without_turning_the_first_gift_into_a_wage_for_work
    (Person Kind : Type)
    (angel : Person)
    (naturalCapacity grace : Kind)
    (bestowed : Person → Kind → Prop)
    (fittedTo : Kind → Kind → Prop)
    (earns : Person → Kind → Prop)
    (creation : bestowed angel naturalCapacity)
    (design : fittedTo grace naturalCapacity)
    (provision : ∀ p a g, bestowed p a → fittedTo g a → bestowed p g)
    (gratuitous : ¬ earns angel grace)
    : (bestowed angel grace ∧ fittedTo grace naturalCapacity) ∧ ¬ (∀ p g, bestowed p g → earns p g) := by
  have g := provision _ _ _ creation design
  exact ⟨⟨g,design⟩,fun f => gratuitous (f _ _ g)⟩

/-- ST I. 62.6, ad 3 Species, individuals and impediments. -/
theorem different_species_of_angels_and_individual_humans_within_one_species_do_not_supply_the_same_kind_of_comparison
    (Person Kind : Type)
    (first second angelOne angelTwo : Person)
    (species : Person → Kind)
    (capacity exercise : Person → Nat)
    (hindered : Person → Prop)
    (humanKind : species first = species second)
    (angels : species angelOne ≠ species angelTwo)
    (naturalOrder : capacity first < capacity second)
    (interference : ¬ hindered first ∧ hindered second)
    (response : exercise second < exercise first)
    : (species first = species second ∧ species angelOne ≠ species angelTwo) ∧ (hindered second ∧ ¬ (∀ x y, capacity x < capacity y → exercise x < exercise y)) := by
  exact ⟨⟨humanKind,angels⟩,interference.2,fun f => Nat.lt_asymm (f _ _ naturalOrder) response⟩

end Aquinas.Prima
