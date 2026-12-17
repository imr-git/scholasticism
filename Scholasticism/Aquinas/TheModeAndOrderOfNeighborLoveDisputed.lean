import Scholasticism.Aquinas.WholeheartedLoveAndItsFulfillmentDisputed

namespace Aquinas.TheModeAndOrderOfNeighborLoveDisputed

/-- II-II.44.7, arg. 1. The objector contrasts the command in Matthew 5 to love even enemies with the narrow everyday sense of neighbor as someone close to oneself. -/
theorem the_objection_from_enemy_love_treats_neighbor_as_restricted_to_everyday_proximity
    {P : Type}
    (enemy locallyNear mustLove : P → Prop)
    (distantEnemy : P)
    (enemyCase : enemy distantEnemy)
    (distant : ¬ locallyNear distantEnemy)
    (matthew : ∀ p, enemy p → mustLove p) :
    ¬ (∀ p, mustLove p → locallyNear p) := fun h => distant (h distantEnemy (matthew distantEnemy enemyCase))

/-- II-II.44.7, arg. 2. The objection takes love of self as the origin of expressions of friendship and treats priority of source as precluding the asserted comparison. -/
theorem the_objection_from_aristotles_account_of_friendship_takes_likeness_to_self_love_as_equality_of_priority
    {A : Type}
    (sourceOf prior : A → A → Prop)
    (selfLove neighborLove : A)
    (aristotle : sourceOf selfLove neighborLove)
    (orderRule : ∀ a b, sourceOf a b → prior a b)
    (strict : ∀ a, ¬ prior a a) :
    selfLove ≠ neighborLove := fun h => strict neighborLove (h ▸ orderRule selfLove neighborLove aristotle)

/-- II-II.44.7, arg. 3. The objector treats the difference in natural origin as a reason against the comparison, on the assumption that likeness would require equal naturalness. -/
theorem the_objection_from_natural_self_love_identifies_as_oneself_with_the_same_mode_of_origin
    {A : Type}
    (naturalInSameSense comparableAsPrecept : A → Prop)
    (neighborLove : A)
    (differentOrigin : ¬ naturalInSameSense neighborLove)
    (assimilation : ∀ a, comparableAsPrecept a → naturalInSameSense a) :
    ¬ comparableAsPrecept neighborLove := fun h => differentOrigin (assimilation neighborLove h)

/-- II-II.44.7, s. c.. The contrary authority gives the comparison as part of the wording of the second command. -/
theorem matthew_twenty_two_explicitly_compares_neighbor_love_to_self_love
    {C : Type}
    (includesComparison governsNeighborLove : C → Prop)
    (second : C)
    (matthew : includesComparison second ∧ governsNeighborLove second) :
    ∃ c, includesComparison c ∧ governsNeighborLove c := ⟨second, matthew⟩

structure LoveComparison where
  forDivineEnd : Bool
  withinGood : Bool
  forPersonsGood : Bool
  intensity : Nat

def similarInMode (x y : LoveComparison) : Prop :=
  x.forDivineEnd = y.forDivineEnd ∧ x.withinGood = y.withinGood ∧
    x.forPersonsGood = y.forPersonsGood

/-- II-II.44.7, ad arg.. The joint reply employs the response’s three likenesses of love, namely the divine end, the rule of good and the beneficiary’s own good. An explicit comparison satisfies all three while allowing unequal intensity. -/
theorem likeness_in_the_three_respects_of_neighbor_love_is_compatible_with_unequal_intensity :
    ∃ x y : LoveComparison, x.forDivineEnd = true ∧ x.withinGood = true ∧
      x.forPersonsGood = true ∧ similarInMode x y ∧ x.intensity ≠ y.intensity := by
  exact ⟨⟨true, true, true, 2⟩, ⟨true, true, true, 1⟩, rfl, rfl, rfl,
    ⟨rfl, rfl, rfl⟩, by decide⟩

/-- II-II.44.8, arg. 1. The objector assumes each person has already received the amount due and treats the further preference as harmless, arguing from absence of injury to absence of breach. -/
theorem the_objection_from_a_minimum_due_treats_the_additional_preference_for_another_as_causing_no_injury
    {A : Type}
    (injures violatesPrecept : A → Prop)
    (preference : A)
    (noInjury : ¬ injures preference)
    (breach : ∀ a, violatesPrecept a → injures a) :
    ¬ violatesPrecept preference := fun h => noInjury (breach preference h)

/-- II-II.44.8, arg. 2. The objection infers absence of a precept from the alleged absence of scriptural teaching of this order. -/
theorem the_objection_from_scriptural_silence_requires_the_order_of_love_to_lack_every_relevant_expression_in_scripture
    {C : Type}
    (underPrecept taughtByScripture : C → Prop)
    (orderOfLove : C)
    (sufficiency : ∀ c, underPrecept c → taughtByScripture c)
    (silence : ¬ taughtByScripture orderOfLove) :
    ¬ underPrecept orderOfLove := fun h => silence (sufficiency orderOfLove h)

/-- II-II.44.8, arg. 3. The objection contrasts the undifferentiated wording of the neighbor precept with the order claimed for different recipients. -/
theorem uniform_wording_would_exclude_ordered_claims_only_if_it_required_uniform_degree_of_love
    {C : Type}
    (usesOneWord forgoesDegrees prescribesOrder : C → Prop)
    (command : C)
    (neighbor : usesOneWord command)
    (proposedInference : ∀ c, usesOneWord c → forgoesDegrees c)
    (opposition : ∀ c, forgoesDegrees c → ¬ prescribesOrder c) :
    ¬ prescribesOrder command := opposition command (proposedInference command neighbor)

/-- II-II.44.8, s. c.. The contrary argument connects what God effects by grace with what the law teaches, and reads the Song as attributing the order of love to God. -/
theorem jeremiahs_law_on_the_heart_and_the_song_of_songs_ordered_love_supply_distinct_premises
    {G : Type}
    (effectedByGrace taughtByPrecept : G → Prop)
    (orderOfCharity : G)
    (song : effectedByGrace orderOfCharity)
    (jeremiah : ∀ g, effectedByGrace g → taughtByPrecept g) :
    taughtByPrecept orderOfCharity := jeremiah orderOfCharity song

/-- II-II.44.8, ad 1. The reply claims that excessive priority can deprive a person with a stronger claim. In the illustrative fixed-provision case the total equals the two dues, and over-allocation to the second forces a shortfall to the first. -/
theorem with_a_fixed_provision_assigning_more_than_the_second_claim_leaves_less_than_the_first_claim
    (dueFirst dueSecond assignedFirst assignedSecond : Nat)
    (fixedTotal : assignedFirst + assignedSecond = dueFirst + dueSecond)
    (overAssigned : dueSecond < assignedSecond) :
    assignedFirst < dueFirst := by omega

/-- II-II.44.8, ad 2. Aquinas interprets bodily life in First John 3 against the neighbor’s participation in the spiritual good. The earlier argument about participation supplies this link in the four-object ordering. -/
theorem the_ordering_of_the_neighbors_spiritual_good_and_ones_bodily_good_supplies_one_link_in_the_scriptural_comparison
    {G : Type}
    (personal derivative : G → Prop)
    (greaterGround : G → G → Prop)
    (neighborsSpiritualGood bodily : G)
    (neighbor : personal neighborsSpiritualGood)
    (body : derivative bodily)
    (participation : ∀ x y, personal x → derivative y → greaterGround x y) :
    greaterGround neighborsSpiritualGood bodily := Aquinas.CharityAndOrder.participation_in_person_has_priority_over_a_derived_bodily_good personal derivative greaterGround neighborsSpiritualGood bodily neighbor body participation

/-- II-II.44.8, ad 3. The reply draws the comparison from the relationship named in neighbor. The prior proof leaves differences of nearness compatible with the same beatitude willed to both. -/
theorem the_same_good_willed_to_two_neighbors_does_not_erase_differences_of_nearness_under_the_command
    {P R : Type}
    (wishedBeatitude : P → Prop)
    (nearness : P → R)
    (nearer farther : P)
    (universalGood : wishedBeatitude nearer ∧ wishedBeatitude farther)
    (difference : nearness nearer ≠ nearness farther) :
    ¬ (∀ x y, wishedBeatitude x → wishedBeatitude y → nearness x = nearness y) := Aquinas.CharityAndOrder.equal_goodwill_in_one_respect_allows_unequal_nearness_in_another wishedBeatitude nearness nearer farther universalGood difference

end Aquinas.TheModeAndOrderOfNeighborLoveDisputed
