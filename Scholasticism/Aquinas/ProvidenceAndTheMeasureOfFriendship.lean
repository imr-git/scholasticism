import Scholasticism.Aquinas.MoralLoveEffects
import Scholasticism.Aquinas.TheGoodOfExistenceAndTheFaultOfTheSinner

namespace Aquinas.ProvidenceAndTheMeasureOfFriendship

/-- I-II.28.3 arg. 1, co., ad 1. Love can occasion exclusive attention
when meditation is intense. Ordinary attention on a second occasion
can coexist with love there. The conditional cause need not always act. -/
theorem the_lover_who_retains_command_of_himself_is_compatible_with_a_disposition_to_absorption
    {E : Type} (quiet absorbed : E) (loves meditates intensely attendingElsewhere : E → Prop)
    (first : loves quiet) (second : loves absorbed) (steady : attendingElsewhere quiet)
    (focused : intensely absorbed) (thinking : ∀ e, loves e → meditates e)
    (withdrawal : ∀ e, meditates e → intensely e → ¬ attendingElsewhere e) :
    (meditates quiet ∧ ¬ intensely quiet) ∧
    (meditates absorbed ∧ ¬ attendingElsewhere absorbed) ∧
    ¬ (∀ e, loves e → ¬ attendingElsewhere e) := by
  have ordinary := thinking quiet first
  have intense := thinking absorbed second
  exact ⟨⟨ordinary, fun excess => withdrawal quiet ordinary excess steady⟩,
    ⟨intense, withdrawal absorbed intense focused⟩, fun all => all quiet first steady⟩

/-- I-II.28.3 arg. 2, ad 2. Let an act have both an object of pursuit
and an intended beneficiary. Seeking an external good for oneself and
seeking one for a friend agree in object and differ in ultimate recipient. -/
theorem the_same_external_good_can_be_sought_under_two_different_final_references
    {P G : Type} (lover friend : P) (g : G) (external : P → G → Prop)
    (beneficiary : Bool → P) (object : Bool → G) (apart : lover ≠ friend)
    (outside : external lover g) (sameObject : ∀ act, object act = g)
    (desire : beneficiary false = lover) (service : beneficiary true = friend) :
    (∀ act, external lover (object act)) ∧ beneficiary false = lover ∧
    beneficiary true ≠ lover ∧ beneficiary false ≠ beneficiary true := by
  exact ⟨fun act => sameObject act ▸ outside, desire,
    fun self => apart (self.symm.trans service), fun equal => apart (desire.symm.trans (equal.trans service))⟩

/-- I-II.28.3 arg. 3, co., ad 3. Concern and service genuinely
terminate in a second person even when the lover assigns that person's
good the same measure of affection as his own. -/
theorem one_can_act_for_a_friends_own_good_without_loving_the_friend_more_than_oneself
    {P G : Type} (lover friend : P) (g : G) (wills exclusive actsFor : P → G → P → Prop)
    (measure : P → Nat) (other : lover ≠ friend) (wish : wills lover g friend)
    (service : actsFor lover g friend) (equal : measure friend = measure lover)
    (onlySelf : ∀ p a q, exclusive p a q → wills p a q → p = q) :
    (wills lover g friend ∧ actsFor lover g friend ∧ ¬ exclusive lover g friend) ∧
      ¬ (measure lover < measure friend) := by
  have beyond := Aquinas.MoralLoveEffects.friendship_goes_beyond_self_interest
    wills exclusive lover friend g wish other onlySelf
  exact ⟨⟨wish, service, beyond⟩, equal ▸ Nat.lt_irrefl _⟩

/-- I-II.28.3 s.c. and I.20.2 ad 1. Care for another explains the
predicate applied analogically to God. It is insufficient to establish
either a spatial change or a loss of divine power. -/
theorem the_dionysian_providence_can_reach_the_creature_with_undiminished_power
    {P M : Type} (god creature : P) (will care moved reaches : P → P → Prop)
    (power : Bool → M) (love : will god creature)
    (provide : ∀ a b, will a b → care a b) (outward : ∀ a b, care a b → reaches a b)
    (stable : ¬ moved god creature) (full : power false = power true) :
    (reaches god creature ∧ ¬ moved god creature) ∧
    ¬ (reaches god creature → power false ≠ power true) := by
  have result := Aquinas.Prima.providential_action_for_the_beloved_is_the_relevant_sense_of_going_outside_oneself
    P god creature will care moved reaches love provide outward stable
  exact ⟨result, fun loses => loses result.1 full⟩

end Aquinas.ProvidenceAndTheMeasureOfFriendship
