import Scholasticism.Aquinas.MoralBeatitudes
import Scholasticism.Aquinas.ThePurchaseWithinReachAndTheFearThatRemains

namespace Aquinas.TheLeavesOfTheTreeAndTheFirstAppearanceOfItsFruit

/-- I-II.69.2 arg. 1 and ad 1. A person can already possess an aid while hoping for the end to which it leads. The qualification of the object matters. -/
theorem future_enjoyment_of_the_end_leaves_room_for_a_present_aid_to_its_attainment
    {P O : Type} (hopes has : P → O → Prop) (p : P) (goal aid : O)
    (future : ∀ x a, hopes x a → ¬ has x a) (awaited : hopes p goal) (obtained : has p aid) :
    goal ≠ aid ∧ (hopes p goal ∧ ¬ hopes p aid) ∧ ¬ (∀ a, has p a → ¬ hopes p goal) := by
  obtain ⟨ended, _⟩ := ThePurchaseWithinReachAndTheFearThatRemains.completion_ends_a_movement_toward_its_own_term
    hopes has p aid future obtained
  exact ⟨fun eq => ended (eq ▸ awaited), ⟨awaited, ended⟩, fun all => all aid obtained awaited⟩

/-- I-II.69.2 arg. 2 and ad 2. Outward prosperity as in Job can coincide with inward strife as described by Augustine and Aristotle. The distinction also allows spiritual good without outward compensation. -/
theorem outward_prosperity_does_not_remove_the_spiritual_penalty_of_a_divided_will
    {P : Type} (outwardPain inwardPain divided outwardGain inwardGood faithful : P → Prop)
    (wicked good : P) (quiet : ¬ outwardPain wicked) (conflict : divided wicked)
    (cost : ∀ p, divided p → inwardPain p) (lack : ¬ outwardGain good)
    (upright : faithful good) (promise : ∀ p, faithful p → inwardGood p) :
    (inwardPain wicked ∧ ¬ outwardPain wicked) ∧ (inwardGood good ∧ ¬ outwardGain good) ∧
      ¬ (∀ p, ¬ outwardPain p → ¬ inwardPain p) :=
  ⟨⟨cost _ conflict, quiet⟩, ⟨promise _ upright, lack⟩, fun all => all _ quiet (cost _ conflict)⟩

/-- I-II.69.2 arg. 3 and ad 3. First John affirms present filiation and postpones its final manifestation. -/
theorem present_filiation_and_future_manifestation_require_different_predicates
    {S : Type} (children manifest sight : S → Prop) (now future : S)
    (sons : children now) (hidden : ¬ manifest now) (appears : manifest future)
    (promise : ∀ s, manifest s → sight s) :
    (children now ∧ ¬ manifest now) ∧ (sight future ∧ now ≠ future) ∧
      ¬ (∀ s, children s → manifest s) :=
  ⟨⟨sons, hidden⟩, ⟨promise _ appears, fun eq => hidden (eq.symm ▸ appears)⟩, fun rule => hidden (rule _ sons)⟩

/-- I-II.69.2 s.c. An apostle already experiencing a reward supplies an instance of present participation. This existential premise does not imply equal achievement in all people or the final transformation of the apostles. -/
theorem the_instance_of_the_apostles_in_augustine_does_not_postulate_universal_present_completion : ∃ (apostle begins transformed : Bool → Prop),
    (∃ p, apostle p ∧ begins p) ∧ ¬ (∀ p, begins p) ∧ (∀ p, ¬ transformed p) :=
  ⟨fun p => p = true, fun p => p = true, fun _ => False, ⟨true, rfl, rfl⟩,
    fun all => Bool.noConfusion (all false), fun _ => id⟩

/-- I-II.69.2 co. A tree can be green before the appearance of fruit. Its first fruit can appear before it ripens. Both stages ground hope, only the latter includes an actual beginning of fruit. -/
theorem the_green_tree_and_the_tree_bearing_young_fruit_supply_different_grounds_for_hope : ∃ (green young ripe grounds : Nat → Prop),
    (green 1 ∧ grounds 1 ∧ ¬ young 1) ∧ (young 2 ∧ grounds 2 ∧ ¬ ripe 2) ∧
    ripe 3 ∧ ¬ (∀ s, grounds s → young s) ∧ ¬ (∀ s, young s → ripe s) := by
  refine ⟨fun s => 1 ≤ s, fun s => 2 ≤ s, fun s => 3 ≤ s, fun s => 1 ≤ s,
    ⟨by decide, by decide, by decide⟩, ⟨by decide, by decide, by decide⟩, by decide, ?_, ?_⟩
  · intro all
    exact (by decide : ¬ (2 : Nat) ≤ 1) (all 1 (by decide))
  · intro all
    exact (by decide : ¬ (3 : Nat) ≤ 2) (all 2 (by decide))

/-- I-II.69.2 co. and ad 3. The same reward can begin now and be consummated later. One present instance suffices to disprove an inference from inchoation to present completion. -/
theorem one_promised_reward_can_belong_to_both_lives_under_different_degrees
    {R S : Type} (begins complete : R → S → Prop) (now future : S) (r : R)
    (first : begins r now ∧ ¬ complete r now) (last : complete r future) :
    (begins r now ∧ complete r future) ∧ now ≠ future ∧
      ¬ (∀ x, begins x now → complete x now) := by
  obtain ⟨here, there, distinct⟩ := MoralBeatitudes.a_reward_can_begin_before_its_completion
    begins complete now future r first last
  exact ⟨⟨here, there⟩, distinct, fun all => first.2 (all r here)⟩

/-- I-II.69.2 ad 2. In Mark the hundredfold of the present age is qualified by persecutions. Present suffering is therefore compatible with this reward. -/
theorem marks_hundredfold_in_the_present_age_does_not_promise_freedom_from_persecution
    {P : Type} (receives suffers : P → Prop) (disciple : P)
    (returnGift : receives disciple) (trials : suffers disciple) :
    (∃ p, receives p ∧ suffers p) ∧ ¬ (∀ p, receives p → ¬ suffers p) :=
  ⟨⟨disciple, returnGift, trials⟩, fun all => all _ returnGift trials⟩

/-- I-II.69.2 co. For those who mourn, Chrysostom expressly allows consolation in both lives. The classification of interpreters cannot be construed as a disjoint partition of the rewards. -/
theorem consolation_in_both_lives_excludes_an_exclusive_partition_in_chrysostom
    {R : Type} (present future : R → Prop) (consolation : R)
    (here : present consolation) (there : future consolation) :
    ¬ (∀ r, present r → ¬ future r) ∧ ¬ (∀ r, future r → ¬ present r) :=
  ⟨fun h => h _ here there, fun h => h _ there here⟩

end Aquinas.TheLeavesOfTheTreeAndTheFirstAppearanceOfItsFruit
