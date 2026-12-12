import Scholasticism.Aquinas.DisobedienceAndCharity

namespace Aquinas.GratitudeAndBenefit

/-- II-II.106.1, co.. A particular freely given benefit supplies a moral debt even in the absence of the public dignity grounding observance. -/
theorem a_person_without_public_office_can_be_owed_gratitude
    {P : Type}
    (freelyBenefits owedGratitude holdsDignity : P → Prop)
    (benefactor : P)
    (gift : freelyBenefits benefactor)
    (debt : ∀ p, freelyBenefits p → owedGratitude p)
    (privatePerson : ¬ holdsDignity benefactor) :
    ∃ p, owedGratitude p ∧ ¬ holdsDignity p := ⟨benefactor, debt benefactor gift, privatePerson⟩

/-- II-II.106.2, co.. Aquinas distinguishes the continuous gift of innocence from the gratuity of pardon considered in relation to the recipient. -/
theorem magnitude_of_the_gift_and_gratuity_relative_to_the_recipient_can_rank_differently
    {G : Type}
    (greaterAbsolutely moreGratuitousForRecipient : G → G → Prop)
    (preservation pardon : G)
    (magnitude : greaterAbsolutely preservation pardon)
    (gratuity : moreGratuitousForRecipient pardon preservation)
    (asymmetric : ∀ a c, moreGratuitousForRecipient a c → ¬ moreGratuitousForRecipient c a) :
    ¬ (∀ a c, greaterAbsolutely a c → moreGratuitousForRecipient a c) := fun h => asymmetric pardon preservation gratuity (h preservation pardon magnitude)

/-- II-II.106.3, co.. Aquinas makes a distinction for benefactors parallel to that made for parents in q.101. -/
theorem need_can_add_support_to_the_recognition_due_a_benefactor
    {P : Type}
    (benefactor inNeed owedHonor owedSupport : P → Prop)
    (person : P)
    (gift : benefactor person)
    (poverty : inNeed person)
    (honor : ∀ p, benefactor p → owedHonor p)
    (support : ∀ p, benefactor p → inNeed p → owedSupport p) :
    owedHonor person ∧ owedSupport person := Aquinas.PietyAndRelations.need_can_add_support_to_the_honor_owed_a_parent benefactor inNeed owedHonor owedSupport person gift poverty honor support

/-- II-II.106.4, co.. An inward response is due immediately while the time for a reciprocal gift depends on what suits the benefactor. -/
theorem prompt_gratitude_of_will_can_precede_a_suitable_material_return
    {T : Type}
    (owesAcknowledgment suitableForReturn owesImmediateGift : T → Prop)
    (now : T)
    (thanks : owesAcknowledgment now)
    (untimely : ¬ suitableForReturn now)
    (dueTime : ∀ t, owesImmediateGift t → suitableForReturn t) :
    owesAcknowledgment now ∧ ¬ owesImmediateGift now := ⟨thanks, fun h => untimely (dueTime now h)⟩

/-- II-II.106.5, co.. The affection of the giver can distinguish gifts of equal material size when gratitude is assessed. -/
theorem equal_transfers_can_differ_in_generosity_of_intention
    {G M I : Type}
    (amount : G → M)
    (intention : G → I)
    (first second : G)
    (equality : amount first = amount second)
    (disposition : intention first ≠ intention second) :
    ¬ (∀ x y, amount x = amount y → intention x = intention y) := fun h => disposition (h first second equality)

/-- II-II.106.6, co. For a numeric model, a reciprocation offers more than simple repayment exactly by adding a positive surplus. -/
theorem a_return_beyond_equivalence_contains_a_positive_free_excess (gift returned : Nat) :
    gift < returned ↔ ∃ surplus : Nat, 0 < surplus ∧ returned = gift + surplus := by
  constructor
  · intro h
    exact ⟨returned - gift, by omega, by omega⟩
  · rintro ⟨surplus, positive, amount⟩
    omega

end Aquinas.GratitudeAndBenefit
