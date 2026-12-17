import Scholasticism.Aquinas.MoralDesire
import Scholasticism.Aquinas.MoralCandidates

namespace Aquinas.TheWaterFromTheWellAndTheMeasureOfWealth

/-- I-II.30.4 co. The water at the well relieves thirst on an occasion.
A finite ration may be needed again. There can always be another
occasion without ever requesting an infinite ration on one occasion. -/
theorem recurrence_of_a_finite_ration_and_increase_beyond_every_proposed_quantity_are_distinct
    (ration : Nat) (need seek : Nat → Nat) (finiteAtEach : ∀ day, need day = ration)
    (increase : ∀ limit, limit < seek limit) :
    (∀ day, ∃ later, day < later ∧ need later = ration) ∧
    (∃ bound, ∀ day, need day ≤ bound) ∧ ¬ (∃ bound, ∀ stage, seek stage ≤ bound) := by
  obtain ⟨uniform, unbounded⟩ := Aquinas.MoralDesire.recurrence_and_unbounded_acquisition
    ration need seek finiteAtEach increase
  exact ⟨fun day => ⟨day+1, Nat.lt_succ_self day, finiteAtEach _⟩, ⟨ration, uniform⟩, unbounded⟩

/-- I-II.30.4 s.c., co. Compare two rules for evaluating the next unit of
money. Under a life-sustaining end, a further unit above sufficiency adds
nothing to what is needed. Valuing the amount for itself always prefers
the successor. I-II.2.1 explains the subordination of money in the first case. -/
theorem enough_to_supply_life_and_increasing_a_hoard_rank_the_same_addition_differently
    {G : Type} (subordinate : G → G → Prop) (natural artificial : G → Prop) (life money : G)
    (support : ∀ g, natural g → subordinate g life)
    (exchange : ∀ g, artificial g → ∃ n, natural n ∧ subordinate g n)
    (coin : artificial money) (need : Nat) :
    ¬ Aquinas.MoralCandidates.Final subordinate money ∧
    (∀ n, need ≤ n → min (n+1) need = min n need) ∧
      (∀ n : Nat, n < n+1) ∧ ¬ (∃ n : Nat, ∀ m, m ≤ n) := by
  refine ⟨Aquinas.MoralCandidates.wealth_instrumental subordinate natural artificial life
    support exchange (Or.inr coin), ?_, Nat.lt_succ_self, ?_⟩
  · intro n enough
    rw [Nat.min_eq_right (Nat.le_trans enough (Nat.le_succ n)), Nat.min_eq_right enough]
  · rintro ⟨n, greatest⟩
    exact Nat.not_succ_le_self n (greatest (n+1))

/-- I-II.30.4 arg. 1, ad 1. Each particular target can terminate a
finite pursuit even though there is no final member of all its targets.
Here the target at stage n is n+1 and the good attained then is exactly it. -/
theorem determinate_ends_at_every_stage_do_not_imply_a_last_target_of_the_entire_series :
    ∃ target reached : Nat → Nat, (∀ n, reached n = target n) ∧
      (∀ n, target n < target (n+1)) ∧ ¬ (∃ b, ∀ n, target n ≤ b) := by
  exact ⟨Nat.succ, Nat.succ, fun _ => rfl, fun n => Nat.lt_succ_self _,
    fun ⟨b, all⟩ => Nat.not_succ_le_self b (all b)⟩

/-- I-II.30.4 arg. 2, ad 2. Rational iteration admits a further term
outside each finite segment. A common concept can apply to every one
of the terms even when no finite segment contains all its instances. -/
theorem a_single_universal_rule_can_cover_every_finite_term_without_a_last_term
    (fallsUnder : Nat → Prop) (initial : fallsUnder 0)
    (nextTerm : ∀ n, fallsUnder n → fallsUnder (n+1)) :
    (∀ n, fallsUnder n) ∧ (∀ bound, ∃ n, fallsUnder n ∧ bound < n) ∧
      ¬ (∃ bound, ∀ n, fallsUnder n → n ≤ bound) := by
  have all : ∀ n, fallsUnder n := fun n => Nat.rec initial nextTerm n
  exact ⟨all, fun b => ⟨b+1, all _, Nat.lt_succ_self _⟩,
    fun ⟨b, cover⟩ => Nat.not_succ_le_self b (cover (b+1) (all _))⟩

/-- I-II.30.4 arg. 3, ad 3. At each finite stage a desired good is attained
and a further desired good remains. One attainment is sufficient for the
corresponding delight without requiring that all desire be satisfied. -/
theorem delight_at_an_attained_good_can_recur_while_some_desired_good_is_still_unattained :
    ∃ (wants : Nat → Prop) (has delightsIn : Nat → Nat → Prop),
      (∀ t g, delightsIn t g ↔ wants g ∧ has t g) ∧
      ∀ t, (∃ g, delightsIn t g) ∧ (∃ g, wants g ∧ ¬ has t g) := by
  refine ⟨fun _ => True, fun t g => g ≤ t, fun t g => g ≤ t, ?_, ?_⟩
  · exact fun _ _ => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  · exact fun t => ⟨⟨t, Nat.le_refl _⟩, t+1, trivial, Nat.not_succ_le_self _⟩

/-- I-II.30.4 arg. 2, Leonine VI p. 212. If a fitting object must be
proportioned, an object lacking proportion is excluded. With the positive
variant both proportion and fittingness can hold of that very object. -/
theorem the_negative_premise_about_proportion_is_essential_to_the_second_objection :
    (∀ fitting proportioned : Prop, (fitting → proportioned) → ¬ proportioned → ¬ fitting) ∧
    (∃ fitting proportioned : Prop, (fitting → proportioned) ∧ proportioned ∧ fitting) := by
  exact ⟨fun _ _ requires lacking fits => lacking (requires fits), True, True, id, trivial, trivial⟩

end Aquinas.TheWaterFromTheWellAndTheMeasureOfWealth
