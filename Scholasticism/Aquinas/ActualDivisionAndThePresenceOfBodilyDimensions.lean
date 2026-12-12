import Scholasticism.Aquinas.TheDirectGiftAndTheChangingRelationsOfBodyAndSoul

namespace Aquinas.ActualDivisionAndThePresenceOfBodilyDimensions

/-- III.76.3, arg. 1. The objection starts from the species’ capacity for further division and treats all potentially distinguishable parts as already numbered occurrences. -/
theorem unlimited_possible_division_would_give_unlimited_actual_occurrences_only_if_every_possible_division_counted_as_actual
    {Q : Type}
    (possible actual : Q → Prop)
    (anyCase : ∀ q, possible q)
    (collapse : ∀ q, possible q → actual q) :
    ∀ q, actual q := fun q => collapse _ (anyCase q)

/-- III.76.3, ad 1. Aquinas says number follows actual division. A greater possible count differs from the current count, even though further division is always possible. That arithmetic difference refutes the move from potential multiplicity to an already realized infinite multitude. -/
theorem an_unbounded_range_of_possible_partition_sizes_can_exceed_the_finite_count_of_actual_parts
    (actualCount : Nat)
    (possibleCount : Nat → Prop)
    (divisibility : ∀ n, ∃ k, n < k ∧ possibleCount k) :
    ∃ k, possibleCount k ∧ actualCount < k ∧ actualCount ≠ k := by
  obtain ⟨k,greater,possible⟩ := divisibility actualCount
  exact ⟨k,possible,greater,Nat.ne_of_lt greater⟩

/-- III.76.3, arg. 2. Eyes and ears occupy different positions in the organism. To infer the impossibility of whole presence beneath each part one must transfer those distinct positions to the host’s spatial parts. -/
theorem the_organic_parts_objection_requires_their_bodily_separation_to_be_reproduced_in_the_locations_of_the_host
    {P L : Type}
    (eye ear : P)
    (bodilyLocation signLocation : P → L)
    (distance : bodilyLocation eye ≠ bodilyLocation ear)
    (transfer : ∀ x y, signLocation x = signLocation y → bodilyLocation x = bodilyLocation y) :
    signLocation eye ≠ signLocation ear := fun same => distance (transfer _ _ same)

/-- III.76.3, ad 2. The reply preserves the body’s proper organic distances but predicates presence in the sacrament according to substance. One sign-location can supply the common-term counterexample to the objection’s transfer rule. -/
theorem retained_organic_distance_in_the_body_does_not_make_the_signs_positions_a_copy_of_its_own_positions
    {P L : Type}
    (eye ear : P)
    (bodilyLocation signLocation : P → L)
    (distance : bodilyLocation eye ≠ bodilyLocation ear)
    (sameSign : signLocation eye = signLocation ear) :
    ¬ (∀ x y, signLocation x = signLocation y → bodilyLocation x = bodilyLocation y) := fun transfer => distance (transfer _ _ sameSign)

/-- III.76.3, arg. 3. Aquinas’s objection preserves the category of bodily quantity and makes it the exhaustive explanation of presence. The reply limits that second premise. -/
theorem retaining_true_bodily_nature_would_exclude_whole_presence_in_a_part_if_every_presence_were_locally_extended
    {B : Type}
    (body : B)
    (trulyBodily alwaysExtended whollyUnderPart : B → Prop)
    (nature : trulyBodily body)
    (transfer : ∀ b, trulyBodily b → alwaysExtended b)
    (localRule : ∀ b, alwaysExtended b → ¬ whollyUnderPart b) :
    ¬ whollyUnderPart body := localRule _ (transfer _ nature)

/-- III.76.3, ad 3. The distinction of bodily quantity and sacramental relation makes the distribution of different parts of a local body an inapplicable rule. The earlier article result exhibits a single referent for distinct portions. -/
theorem one_whole_body_can_be_present_to_two_parts_without_the_parts_becoming_one_thing
    {P B : Type}
    (first second : P)
    (body : B)
    (under : B → P → Prop)
    (substantialMode : ∀ p, under body p)
    (distinctParts : first ≠ second) :
    ∃ b, under b first ∧ under b second ∧ first ≠ second := Aquinas.Tertia.presence_in_each_portion_does_not_require_dividing_the_body_into_different_referents P B first second body under substantialMode distinctParts

/-- III.76.3, s. c.. The liturgical text speaks of each recipient and the whole Christ in each portion. The related IV.11 argument distinguishes the recipient’s share measured in the visible species from the whole identity of what is received. -/
theorem unequally_sized_distributed_portions_can_give_the_same_whole_christ
    {P B : Type}
    (first second : P)
    (portion : P → Nat)
    (given : P → B)
    (christ : B)
    (quantities : portion first ≠ portion second)
    (firstWhole : given first = christ)
    (secondWhole : given second = christ) :
    given first = given second ∧ ¬ (∀ p q, given p = given q → portion p = portion q) := Lombard.unequal_quantities_of_the_species_can_be_received_while_the_whole_body_remains_one_for_both_recipients first second portion given christ quantities firstWhole secondWhole

/-- III.76.3, co.. The divided mirror acquires distinct reflections. Aquinas ascribes the Eucharistic gift to one prior consecration covering both actual and potential parts. The whole presence under an undivided part therefore excludes dependence on the later fraction. -/
theorem one_consecration_can_ground_whole_presence_even_in_a_part_not_yet_separated
    {P : Type}
    (potentialPart brokenPart : P)
    (withinConsecration detached wholePresent : P → Prop)
    (both : withinConsecration potentialPart ∧ withinConsecration brokenPart)
    (uncut : ¬ detached potentialPart)
    (extent : ∀ p, withinConsecration p → wholePresent p) :
    (wholePresent potentialPart ∧ wholePresent brokenPart) ∧ ¬ (∀ p, wholePresent p → detached p) := by
  have prior := extent _ both.1
  exact ⟨⟨prior,extent _ both.2⟩,fun h => uncut (h _ prior)⟩

/-- III.76.4, arg. 1. A dimensional whole cannot be locally measured by each smaller part. The argument would exclude dimensions altogether if their presence required that very mode. -/
theorem the_exclusion_of_dimensions_from_a_part_depends_on_predicating_them_in_their_own_dimensional_mode
    {S : Type}
    (sign : S)
    (hasDimensions measuredInPart : S → Prop)
    (smallPart : ¬ measuredInPart sign)
    (identification : ∀ s, hasDimensions s → measuredInPart s) :
    ¬ hasDimensions sign := fun h => smallPart (identification _ h)

/-- III.76.4, ad 1. The body’s total quantity accompanies the substance. Aquinas’s rule indexes the mode to what is directly there, allowing extent to accompany it without matching the dimensions of the sign. -/
theorem presence_by_concomitance_assigns_the_dimensions_the_mode_of_the_substance_that_is_directly_present
    {R M : Type}
    (body quantity : R)
    (substantial spatial : M)
    (mode : R → M)
    (direct : mode body = substantial)
    (follows : mode quantity = mode body)
    (different : substantial ≠ spatial) :
    mode quantity = substantial ∧ mode quantity ≠ spatial := by
  have inherited := follows.trans direct
  exact ⟨inherited,fun h => different (inherited.symm.trans h)⟩

/-- III.76.4, arg. 2. The objection invokes Aristotle against two dimensional quantities in one place and observes the quantity of the species. It assumes the dimension of Christ’s body would be present in the same local mode. -/
theorem the_exclusion_of_two_locally_extended_quantities_reaches_the_second_quantity_only_if_its_presence_is_locally_extended
    {S : Type}
    (sign : S)
    (quantityOfBody occupiedTwice : S → Prop)
    (boundary : ¬ occupiedTwice sign)
    (localRule : ∀ s, quantityOfBody s → occupiedTwice s) :
    ¬ quantityOfBody sign := fun h => boundary (localRule _ h)

/-- III.76.4, ad 2. Aquinas leaves the usual rule for two quantities compared to place in force. The quantity of the visible sign is locally measured and the body’s accompanies substance. The argument needs the distinction between these roles. -/
theorem the_objection_to_two_local_quantities_does_not_reach_quantity_present_through_a_different_relation
    {Q : Type}
    (signQuantity bodyQuantity : Q)
    (reallyPresent commensurate : Q → Prop)
    (signCase : commensurate signQuantity)
    (bodyCase : reallyPresent bodyQuantity ∧ ¬ commensurate bodyQuantity) :
    signQuantity ≠ bodyQuantity ∧ ¬ (∀ q, reallyPresent q → commensurate q) := ⟨fun h => bodyCase.2 (h ▸ signCase),fun h => bodyCase.2 (h _ bodyCase.1)⟩

/-- III.76.4, arg. 3. The greater body extends beyond the smaller if both are placed alongside each other and measured in the same way. The objection adds that the sacramental presence must then extend beyond the consecrated signs. -/
theorem a_greater_dimension_would_extend_beyond_the_sign_under_a_rule_based_on_juxtaposed_measures
    {Q : Type}
    (body : Q)
    (greater placedSideBySide extendsBeyond : Q → Prop)
    (size : greater body)
    (comparison : ∀ q, greater q → placedSideBySide q → extendsBeyond q)
    (boundary : ¬ extendsBeyond body) :
    ¬ placedSideBySide body := fun h => boundary (comparison _ size h)

/-- III.76.4, ad 3. The reply denies that the greater dimensions are present according to their characteristic mode of commensuration. No extension beyond the sign follows under this description. -/
theorem inequality_of_measures_does_not_locate_a_body_beyond_the_sign_without_the_premise_of_commensuration
    {Q : Type}
    (body : Q)
    (exceedsMeasure commensurate projectsBeyond : Q → Prop)
    (size : exceedsMeasure body)
    (mode : ¬ commensurate body)
    (projection : ∀ q, projectsBeyond q → commensurate q) :
    exceedsMeasure body ∧ ¬ projectsBeyond body := ⟨size,fun h => mode (projection _ h)⟩

/-- III.76.4, s. c.. The body present by the words of the rite remains a body with its quantity. The previous definition of concomitance yields the second mode directly. -/
theorem inseparability_in_being_supplies_the_concomitant_presence_of_bodily_quantity
    {S R : Type}
    (sign : S)
    (body quantity : R)
    (direct : S → R → Prop)
    (joined : R → R → Prop)
    (words : direct sign body)
    (inseparability : joined body quantity) :
    ∃ termGiven, direct sign termGiven ∧ joined termGiven quantity := Aquinas.Tertia.real_union_with_the_body_accounts_for_presence_of_dimensive_quantity S R sign body quantity direct joined words inseparability

end Aquinas.ActualDivisionAndThePresenceOfBodilyDimensions
