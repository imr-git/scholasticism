import Scholasticism.Aquinas.MoralHatred

namespace Aquinas.TheGreaterLoveBehindAnAversion

/-- I-II.29.3 arg. 1, co., ad 1. Fix the love from which this particular
aversion arises. Moving more strongly than a different love of pleasure
does not reverse the inequality with the love that causes the aversion. -/
theorem aversion_to_pain_can_outweigh_pleasure_while_bounded_by_its_own_love_of_preservation
    {A : Type} (aversion preservation pleasure : A)
    (causes : A → A → Prop) (force : A → Nat) (thisCause : causes preservation aversion)
    (bound : ∀ l h, causes l h → ¬ force l < force h)
    (comparison : force pleasure < force aversion) :
    force pleasure < force preservation ∧ ¬ force preservation < force aversion ∧
      pleasure ≠ preservation := by
  obtain ⟨l, named, bounded⟩ := Aquinas.MoralHatred.hatred_cannot_exceed_its_own_causal_love
    (fun h => h = aversion) (fun l => l = preservation) causes (fun a b => force b < force a)
    aversion (fun h same => ⟨preservation, rfl, same ▸ thisCause⟩) bound rfl
  have result : ¬ force preservation < force aversion := named ▸ bounded
  have strict := Nat.lt_of_lt_of_le comparison (Nat.le_of_not_gt result)
  exact ⟨strict, result, fun same => Nat.lt_irrefl _ (same ▸ strict)⟩

/-- I-II.29.3 co., ad 3. Aquinas's two fevers illustrate the difference
between the size of a state and how conspicuous its onset is. The numbers
are an illustrative countermodel to the inversion of those rankings. -/
theorem a_smaller_new_change_can_be_more_conspicuous_than_a_greater_established_state :
    ∃ settled emerging : Bool → Nat, emerging true < settled true ∧
      settled false = settled true ∧ emerging false < emerging true ∧
      settled true - settled false < emerging true - emerging false := by
  exact ⟨fun _ => 4, fun t => if t then 3 else 1, by decide⟩

/-- I-II.29.3 arg. 2, ad 2. The love of oneself supplies the reason
for an aversion that can displace love for a friend. This distinguishes
the rival affection from the love generating the aversion. -/
theorem when_aversion_overcomes_affection_for_a_friend_a_stronger_self_love_can_still_explain_it
    (friendship aversion selfLove : Nat) (displaces : friendship < aversion)
    (fromSelfLove : aversion ≤ selfLove) :
    friendship < selfLove ∧ ¬ selfLove < aversion ∧ friendship ≠ selfLove := by
  have greater := Nat.lt_of_lt_of_le displaces fromSelfLove
  exact ⟨greater, Nat.not_lt_of_ge fromSelfLove, Nat.ne_of_lt greater⟩

/-- I-II.29.3 s.c., co. The causal bound yields at most a non-strict
comparison. Aquinas's second argument supplies the strict premise about
the end and the means. A separate equal-strength example tests the gap. -/
theorem the_strict_comparison_requires_the_order_of_the_end_beyond_the_bound_on_an_effect
    {M : Type} (retreat endward : M) (strength : M → Nat) (serves : M → M → Prop)
    (instrumental : serves retreat endward) (finality : ∀ a b, serves a b → strength a < strength b) :
    (strength retreat ≤ strength endward ∧ strength retreat < strength endward) ∧
      (∃ m n : Nat, m ≤ n ∧ ¬ m < n) := by
  have order := finality retreat endward instrumental
  exact ⟨⟨Nat.le_of_lt order, order⟩, 1, 1, Nat.le_refl _, Nat.lt_irrefl _⟩


end Aquinas.TheGreaterLoveBehindAnAversion
