import Scholasticism.Aquinas.TwoLevelsOfNaturalIntentionAndTheNumberOfFirstFamilies

namespace Aquinas.Prima

/-- ST I. 100.1, arg. 1 Hugh’s two stages of obedience. -/
theorem a_child_free_from_fault_can_lack_the_merit_of_an_obedience_which_the_parent_has_not_yet_completed
    (Person : Type)
    (parent child : Person)
    (completed receivedReward fault : Person → Prop)
    (trial : ¬ completed parent)
    (birth : ¬ fault child)
    (inheritance : receivedReward child → completed parent)
    : (¬ fault child ∧ ¬ receivedReward child) ∧ ¬ (∀ x, ¬ fault x → receivedReward x) := by
  have n := fun h => trial (inheritance h)
  exact ⟨⟨birth,n⟩,fun all => n (all _ birth)⟩

/-- ST I. 100.1, arg. 2 The inference from origin to absence. -/
theorem the_nontransmission_of_grace_contains_no_premise_excluding_an_infusion_at_the_same_time_as_natural_birth
    (Time : Type)
    (birth infusion : Time)
    (byParent byGod gracious : Time → Prop)
    (same : infusion = birth)
    (source : byGod infusion ∧ ¬ byParent infusion)
    (gift : ∀ t, byGod t → gracious t)
    : (gracious birth ∧ ¬ byParent birth) ∧ ¬ (∀ t, ¬ byParent t → ¬ gracious t) := by
  subst infusion
  have g := gift _ source.1
  exact ⟨⟨g,source.2⟩,fun all => all _ source.2 g⟩

/-- ST I. 100.1, arg. 3 Subject of justice and source of the soul. -/
theorem the_souls_immediate_creation_leaves_open_a_gift_received_with_it_although_neither_is_transmitted_by_the_parent
    (Person : Type)
    (child : Person)
    (born endowed createdSoul : Person → Nat)
    (byParent bearsGift : Person → Prop)
    (soul : ¬ byParent child)
    (timeOfSoul : createdSoul child = born child)
    (concurrent : endowed child = createdSoul child)
    (receiving : bearsGift child)
    : (endowed child = born child ∧ bearsGift child) ∧ ¬ (∀ x, bearsGift x → byParent x) := by
  exact ⟨⟨concurrent.trans timeOfSoul,receiving⟩,fun h => soul (h _ receiving)⟩

/-- ST I. 100.1, s. c. Anselm on original justice. -/
theorem anselms_conjunction_of_justice_with_rationality_in_the_offspring_is_conditional_on_the_first_parents_remaining_obedient
    (State : Type)
    (innocent fallen : State)
    (rational precedingSin just : State → Prop)
    (first : rational innocent ∧ ¬ precedingSin innocent)
    (second : rational fallen ∧ ¬ just fallen)
    (gift : ∀ s, rational s → ¬ precedingSin s → just s)
    : just innocent ∧ precedingSin fallen ∧ ¬ (∀ s, rational s → just s) := by
  classical
  refine ⟨gift _ first.1 first.2,?_,fun all => second.2 (all _ second.1)⟩
  by_contra n
  exact second.2 (gift _ second.1 n)

/-- ST I. 100.1, co. What passes with the nature. -/
theorem a_species_wide_gift_can_follow_a_shared_nature_even_when_a_parents_personal_characteristic_does_not
    (Person Gift : Type)
    (parent child : Person)
    (justice personal : Gift)
    (shares : Person → Person → Prop)
    (species : Gift → Prop)
    (has : Person → Gift → Prop)
    (generation : shares child parent)
    (endowed : has parent justice)
    (scope : species justice)
    (transfer : ∀ x y g, shares x y → species g → has y g → has x g)
    (comparison : has parent personal ∧ ¬ has child personal)
    : (has child justice ∧ justice ≠ personal) ∧ ¬ (∀ g, has parent g → has child g) := by
  have j := a_gift_to_the_whole_nature_is_communicated_with_that_nature Person Gift parent child justice shares species has generation endowed scope transfer
  exact ⟨⟨j,fun e => comparison.2 (e ▸ j)⟩,fun all => comparison.2 (all _ comparison.1)⟩

/-- ST I. 100.1, ad 1 How Aquinas reads Hugh. -/
theorem receiving_a_habit_with_an_uninjured_nature_does_not_amount_to_inheriting_the_parents_execution_of_the_act
    (Person : Type)
    (parent child : Person)
    (habit hasAct : Person → Prop)
    (common : habit parent ∧ habit child)
    (useNow : hasAct parent ∧ ¬ hasAct child)
    : (habit child ∧ ¬ hasAct child) ∧ parent ≠ child ∧ ¬ (∀ x, habit x → hasAct x) := by
  exact ⟨⟨common.2,useNow.2⟩,fun e => useNow.2 (e ▸ useNow.1),fun h => useNow.2 (h _ common.2)⟩

/-- ST I. 100.1, ad 2 The root of original rectitude. -/
theorem subordination_granted_to_the_nature_requires_grace_in_each_recipient_without_making_grace_a_natural_effect
    (Stage : Type)
    (first fallen child : Stage)
    (naturalPowers obedience dueToNature gracious hasJustice : Stage → Prop)
    (history : naturalPowers first ∧ naturalPowers fallen ∧ obedience first ∧ ¬ obedience fallen)
    (persist : dueToNature first → naturalPowers fallen → obedience fallen)
    (causes : ∀ s, obedience s → (dueToNature s ∨ gracious s))
    (childJustice : hasJustice child)
    (root : ∀ s, hasJustice s → obedience s)
    (gift : ∀ s, obedience s → gracious s)
    : (gracious first ∧ ¬ dueToNature first) ∧ (hasJustice child ∧ gracious child) ∧ ¬ (∀ s, hasJustice s → ¬ gracious s) := by
  have h := loss_of_original_subordination_while_the_natural_powers_remain_excludes_an_exclusively_natural_ground_for_that_order Stage first fallen naturalPowers obedience dueToNature gracious history persist causes
  have g := gift _ (root _ childJustice)
  exact ⟨⟨h.1.2,h.1.1⟩,⟨childJustice,g⟩,fun all => all _ childJustice g⟩

/-- ST I. 100.1, ad 2 The analogy with infusion. -/
theorem the_souls_creation_at_infusion_gives_a_model_for_grace_present_at_birth_without_seminal_propagation
    (Person : Type)
    (child : Person)
    (beginning : Nat)
    (formed infused created graceAt : Person → Nat)
    (derivedBody derivedSoul immediate : Person → Prop)
    (later : beginning < formed child)
    (ordered : ∀ x, formed x ≤ infused x)
    (simultaneous : ∀ x, created x = infused x)
    (body : derivedBody child)
    (source : immediate child)
    (fresh : ∀ x, immediate x → ¬ derivedSoul x)
    (grant : graceAt child = created child)
    : (graceAt child = infused child ∧ ¬ derivedSoul child) ∧ ¬ (∀ x, derivedBody x → derivedSoul x) := by
  have h := Lombard.creation_at_infusion_excludes_both_precreation_at_a_common_beginning_and_propagation_alongside_the_body child beginning formed infused created derivedBody derivedSoul immediate later ordered simultaneous body source fresh
  exact ⟨⟨grant.trans h.1.1,h.2.2.1⟩,h.2.2.2⟩

end Aquinas.Prima
