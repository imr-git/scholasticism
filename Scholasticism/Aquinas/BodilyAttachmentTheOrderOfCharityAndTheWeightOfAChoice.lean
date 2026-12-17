import Scholasticism.Aquinas.CharityAndOrder

namespace Aquinas.BodilyAttachmentTheOrderOfCharityAndTheWeightOfAChoice

/-- I-II.73.5 co., first reason. The intensity of attachment to the mutable good and the extent of aversion from God need not increase together. -/
theorem greater_attachment_to_a_bodily_good_can_coincide_with_less_grave_aversion_from_the_last_end
    {A : Type} (bodily spiritual : A) (attachment aversion gravity : A → Nat)
    (draw : attachment spiritual < attachment bodily)
    (away : aversion bodily < aversion spiritual)
    (matchedRule : aversion bodily < aversion spiritual → gravity bodily < gravity spiritual) :
    (attachment spiritual < attachment bodily ∧ gravity bodily < gravity spiritual) ∧
    ¬ (∀ x y, attachment x < attachment y → gravity x ≤ gravity y) := by
  have graver := matchedRule away
  exact ⟨⟨draw, graver⟩, fun all => Nat.not_le_of_gt graver (all spiritual bodily draw)⟩

/-- I-II.73.5 co., second reason. II-II.26.5 supplies the priority in charity. Applying it to faults requires the further assumptions that the compared objects differ in this respect and the other circumstances match. -/
theorem a_neighbors_participation_in_the_final_good_orders_the_matched_comparison_with_ones_own_bodily_good
    {A G : Type} (bodily spiritual : A) (ownBody neighbor : G) (wronged : A → G)
    (personal derivative : G → Prop) (prior : G → G → Prop) (gravity : A → Nat)
    (objects : wronged bodily = ownBody ∧ wronged spiritual = neighbor)
    (participant : personal neighbor) (overflow : derivative ownBody)
    (dependence : ∀ x y, personal x → derivative y → prior x y)
    (rule : prior (wronged spiritual) (wronged bodily) → gravity bodily < gravity spiritual) :
    prior neighbor ownBody ∧ gravity bodily < gravity spiritual := by
  have p := CharityAndOrder.participation_in_person_has_priority_over_a_derived_bodily_good
    personal derivative prior neighbor ownBody participant overflow dependence
  apply And.intro p
  apply rule
  simpa [objects.1, objects.2] using p

/-- I-II.73.10 co. A sudden weakness despite greater care and a deliberate wrong despite greater capacity support different comparisons. -/
theorem greater_room_to_resist_can_increase_deliberate_responsibility_while_diligence_mitigates_an_unbidden_lapse
    {P : Type} (trained novice : P) (sudden deliberate : P → Nat)
    (care capacity : P → Nat) (diligence : care novice < care trained)
    (ability : capacity novice < capacity trained)
    (weakness : ∀ p q, care p < care q → sudden q < sudden p)
    (choice : ∀ p q, capacity p < capacity q → deliberate p < deliberate q) :
    (sudden trained < sudden novice ∧ deliberate novice < deliberate trained) ∧
    ¬ (∀ p q, sudden p < sudden q → deliberate p ≤ deliberate q) := by
  have mitigated := weakness novice trained diligence
  have aggravated := choice novice trained ability
  exact ⟨⟨mitigated, aggravated⟩, fun all => Nat.not_le_of_gt aggravated (all trained novice mitigated)⟩

end Aquinas.BodilyAttachmentTheOrderOfCharityAndTheWeightOfAChoice
