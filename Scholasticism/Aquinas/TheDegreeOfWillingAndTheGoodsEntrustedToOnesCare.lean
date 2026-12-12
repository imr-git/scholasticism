import Scholasticism.Aquinas.MoralSinGravity

namespace Aquinas.TheDegreeOfWillingAndTheGoodsEntrustedToOnesCare

/-- I-II.73.6 co. A stronger will and a worse object of the will are two grounds. A simple model separates them without identifying one with extrinsic pressure. -/
theorem the_selected_end_can_aggravate_fault_even_when_the_degree_of_resolve_is_the_same
    : ∃ resolve goalDisorder assessment : Bool → Nat,
      resolve true = resolve false ∧ goalDisorder false < goalDisorder true ∧
      assessment false < assessment true ∧
      (∀ a, assessment a = resolve a + goalDisorder a) := by
  let ends : Bool → Nat := fun a => if a then 2 else 1
  exact ⟨fun _ => 1, ends, fun a => 1 + ends a, rfl, by decide, by decide, fun _ => rfl⟩

/-- I-II.73.9 ad 2. Aquinas explicitly restricts the property comparison by the kind of good. Consent to disposal in one class cannot fix the assessment of injury across all classes. -/
theorem the_priority_in_comparing_self_and_neighbor_can_reverse_between_ones_possessions_and_entrusted_goods
    {G : Type} (property entrusted : G) (selfHarm otherHarm : G → Nat)
    (title : selfHarm property < otherHarm property)
    (trust : otherHarm entrusted < selfHarm entrusted) :
    property ≠ entrusted ∧ ¬ (∀ g, selfHarm g ≤ otherHarm g) ∧
    ¬ (∀ g, otherHarm g ≤ selfHarm g) := by
  refine ⟨?_, fun all => Nat.not_le_of_gt trust (all entrusted),
    fun all => Nat.not_le_of_gt title (all property)⟩
  intro eq
  subst entrusted
  exact Nat.lt_asymm title trust

end Aquinas.TheDegreeOfWillingAndTheGoodsEntrustedToOnesCare
