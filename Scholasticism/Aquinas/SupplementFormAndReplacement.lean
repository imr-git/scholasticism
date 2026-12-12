import Scholasticism.Aquinas.SupplementIntegrityAndParts

namespace Aquinas.Supplement

/-- ST Suppl. 80.4. The ox as an objection to assimilation (objection 1). -/
theorem assimilation_of_material_from_animal_food_does_not_make_its_previous_specific_form_persist_in_the_recipient
    (E : Type)
    (earlier later : E)
    (portion specificForm : E → Nat)
    (sameMatter : portion earlier = portion later)
    (transformed : specificForm earlier ≠ specificForm later)
    : ¬ (∀ x y, portion x = portion y → specificForm x = specificForm y) := fun h => transformed (h earlier later sameMatter)

/-- ST Suppl. 80.4. Adam’s rib and Eve (objection 2). -/
theorem material_assigned_exclusively_to_eve_cannot_also_be_assigned_to_adam_under_a_single_recipient_rule
    (E : Type)
    (adam eve : E)
    (recipient : E)
    (allocation : recipient = eve)
    (different : adam ≠ eve)
    : recipient ≠ adam := fun h => different (h.symm.trans allocation)

/-- ST Suppl. 80.4. Historical sharing and exclusive restoration (objection 3). -/
theorem one_material_token_cannot_have_two_different_single_recipients_even_if_it_had_two_historical_subjects
    (E : Type)
    (first second token : E)
    (historical : E → E → Prop)
    (recipient : E → E)
    (history : historical token first ∧ historical token second)
    (persons : first ≠ second)
    : (∃ p, historical p first ∧ historical p second) ∧ ¬ (recipient token = first ∧ recipient token = second) := ⟨⟨token,history⟩,fun h => persons (h.1.symm.trans h.2)⟩

/-- ST Suppl. 80.4. Transmission to a third person (objection 4). -/
theorem a_shared_provenance_for_transmitted_material_can_conflict_with_two_exclusive_claims_even_across_generations
    (E : Type)
    (child former : E)
    (selected : E → Prop)
    (distinct : child ≠ former)
    (claims : selected child ∧ selected former)
    (exclusive : ∀ x y, selected x → selected y → x = y)
    : False := distinct (exclusive child former claims.1 claims.2)

/-- ST Suppl. 80.4. An attempt to close the surplus exception (objection 5). -/
theorem the_suggestion_that_only_surplus_passes_on_fails_in_the_objections_case_if_every_available_portion_was_constitutive
    (E : Type)
    (token : E)
    (available constitutive surplus : E → Prop)
    (allEssential : ∀ p, available p → constitutive p)
    (noOverlap : ∀ p, constitutive p → ¬ surplus p)
    (transferred : available token)
    : ¬ surplus token := noOverlap token (allEssential token transferred)

/-- ST Suppl. 80.4. Participation in the human form (contrary argument 1). -/
theorem whatever_the_article_counts_as_true_human_tissue_falls_under_its_stated_relation_to_the_rational_soul
    (E : Type)
    (belongs informed eligible : E → Prop)
    (form : ∀ x, belongs x → informed x)
    (ground : ∀ x, informed x → eligible x)
    : ∀ x, belongs x → eligible x := fun x h => ground x (form x h)

/-- ST Suppl. 80.4. Integrity and the promise in Luke 21:18 (contrary argument 2). -/
theorem if_omitting_a_constitutive_part_makes_the_body_incomplete_then_full_integrity_excludes_its_omission
    (E : Type)
    (part : E)
    (omitted : E → Prop)
    (complete : Prop)
    (whole : complete)
    (requirement : omitted part → ¬ complete)
    : ¬ omitted part := fun h => requirement h whole

/-- ST Suppl. 80.4. The city’s continuing order through changes of citizens (co.). -/
theorem the_turnover_of_every_officeholder_is_compatible_with_preservation_of_all_the_offices_in_the_city_analogy
    (E : Type)
    (witness : E)
    (oldOccupant : E → Nat)
    (successor : Nat → Nat)
    (distinctOffices : ∀ r s, oldOccupant r = oldOccupant s → r = s)
    (distinctSuccessors : ∀ a b, successor a = successor b → a = b)
    (changed : ∀ r, successor (oldOccupant r) ≠ oldOccupant r)
    : (∀ r s, successor (oldOccupant r) = successor (oldOccupant s) ↔ r = s) ∧ (∃ r, successor (oldOccupant r) ≠ oldOccupant r) := ⟨fun r s => ⟨fun h => distinctOffices r s (distinctSuccessors _ _ h), fun h => h ▸ rfl⟩,⟨witness,changed witness⟩⟩

/-- ST Suppl. 80.4. What kind of flesh is restored? (reply 1). -/
theorem a_new_form_can_classify_the_same_matter_as_human_without_identifying_the_old_ox_form_with_the_new_one
    (E : Type)
    (former present : E)
    (samePortion : E → E → Prop)
    (bovine human : E → Prop)
    (history : samePortion former present)
    (change : bovine former ∧ human present ∧ ¬ bovine present)
    : (∃ x, samePortion x present ∧ bovine x) ∧ (human present ∧ ¬ bovine present) := ⟨⟨former,history,change.1⟩,change.2⟩

/-- ST Suppl. 80.4. Individual and species in the Genesis example (reply 2). -/
theorem the_articles_assignment_of_the_rib_to_eve_follows_from_its_role_in_species_propagation_in_the_recipient
    (E : Type)
    (rib adam eve : E)
    (propagatesTo integralTo : E → E → Prop)
    (genesis : propagatesTo rib eve ∧ ¬ integralTo rib adam)
    (offspring : ∀ p x, propagatesTo p x → integralTo p x)
    : integralTo rib eve ∧ ¬ integralTo rib adam := ⟨offspring rib eve genesis.1,genesis.2⟩

/-- An ordered pair of claims to the same historical portion in Supplement 80.4, reply three. -/
def priorBodilyClaim (degreeA timeA degreeB timeB : Nat) : Prop :=
  degreeB < degreeA ∨ (degreeA = degreeB ∧ timeA < timeB)

theorem allocation_by_degree_of_participation_then_by_earlier_possession_is_exclusive_and_decides_every_unequal_pair
    (degreeA timeA degreeB timeB : Nat) (different : degreeA ≠ degreeB ∨ timeA ≠ timeB) :
    (priorBodilyClaim degreeA timeA degreeB timeB ∨ priorBodilyClaim degreeB timeB degreeA timeA) ∧
    ¬ (priorBodilyClaim degreeA timeA degreeB timeB ∧ priorBodilyClaim degreeB timeB degreeA timeA) := by
  unfold priorBodilyClaim
  omega

/-- ST Suppl. 80.4. Applying the participation rule to transmitted material (reply 4). -/
theorem a_strictly_higher_degree_in_the_child_decides_the_transmitted_portion_independently_of_the_order_of_possession
    (childDegree priorDegree childTime priorTime : Nat)
    (preference : priorDegree < childDegree)
    : priorBodilyClaim childDegree childTime priorDegree priorTime := Or.inl preference

/-- ST Suppl. 80.4. Resolving the extreme case (reply 5). -/
theorem equal_participation_in_two_people_gives_priority_to_the_earlier_person_on_the_articles_own_rule
    (degree earlier later : Nat)
    (chronology : earlier < later)
    : priorBodilyClaim degree earlier degree later := Or.inr ⟨rfl,chronology⟩

/-- ST Suppl. 80.5. The appeal from the less important parts (objection 1). -/
theorem restoring_all_material_ever_cut_as_hair_would_imply_the_larger_claim_only_if_the_priority_rule_were_taken_in_that_material_sense
    (E : Type)
    (hair other : E)
    (allMatterRestored : E → Prop)
    (importance : E → Nat)
    (hairPremise : allMatterRestored hair)
    (ranking : importance hair ≤ importance other)
    (transfer : ∀ x y, allMatterRestored x → importance x ≤ importance y → allMatterRestored y)
    : allMatterRestored other := transfer hair other hairPremise ranking

/-- ST Suppl. 80.5. The argument from the soul’s formative activity (objection 2). -/
theorem formation_by_the_same_soul_would_extend_to_every_historical_material_token_if_formation_of_any_sort_guaranteed_its_return
    (E : Type)
    (historicalToken : E)
    (informed restored : E → Prop)
    (inTheBody : informed historicalToken)
    (broadRule : ∀ p, informed p → restored p)
    : restored historicalToken := broadRule historicalToken inTheBody

/-- ST Suppl. 80.5. Divisibility and the definition of the whole (objection 3). -/
theorem defining_completeness_as_return_of_every_historical_portion_would_exclude_completeness_as_soon_as_one_portion_is_missing
    (E : Type)
    (token : E)
    (restored : E → Prop)
    (complete : Prop)
    (missing : ¬ restored token)
    (definitionOfWhole : complete → ∀ p, restored p)
    : ¬ complete := fun h => missing (definitionOfWhole h token)

/-- ST Suppl. 80.5. The quantity or density objection (contrary argument 1). -/
theorem when_distinct_historical_inputs_exceed_an_ordinary_bodys_capacity_they_cannot_all_be_accommodated_in_that_capacity
    (first second capacity : Nat)
    (turnover : capacity < first + second)
    : ¬ first + second ≤ capacity := by omega

/-- ST Suppl. 80.5. One portion and two historical owners (contrary argument 2). -/
theorem a_unique_destination_for_shared_material_precludes_restoring_it_to_each_person_with_whom_it_was_ever_associated
    (E : Type)
    (first second material : E)
    (belongs : E → E → Prop)
    (owner : E → E)
    (past : belongs material first ∧ belongs material second)
    (persons : first ≠ second)
    : ¬ (∀ p x, belongs p x → owner p = x) := fun h => persons ((h material first past.1).symm.trans (h material second past.2))

/-- ST Suppl. 80.5. The structural whole and the lifetime accumulation (co.). -/
theorem replacing_lost_material_while_preserving_quantity_does_not_require_accumulating_both_the_outgoing_and_incoming_material
    (retained lost replacement : Nat)
    (fullReplacement : replacement = lost)
    (nonzero : 0 < lost)
    : retained + replacement = retained + lost ∧ retained + replacement < retained + lost + replacement := by omega

/-- ST Suppl. 80.5. Growth and replacement in Augustine’s example (reply 1). -/
theorem growth_into_a_new_position_and_equal_replacement_of_a_lost_position_have_different_effects_on_total_size
    (initial added lost replacement : Nat)
    (growth : 0 < added)
    (availability : lost ≤ initial)
    (renewal : replacement = lost)
    : initial < initial + added ∧ initial - lost + replacement = initial := by omega

/-- ST Suppl. 80.5. Two respects of one part, or two classes of parts? (reply 2). -/
theorem the_same_named_bodily_part_can_have_a_stable_formal_place_while_its_material_description_changes
    (E : Type)
    (earlier later : E)
    (role token : E → Nat)
    (samePlace : role earlier = role later)
    (change : token earlier ≠ token later)
    : ¬ (∀ x y, role x = role y → token x = token y) := fun h => change (h earlier later samePlace)

/-- ST Suppl. 80.5. Indeterminate and determinate dimensions (reply 3). -/
theorem determinate_placement_can_distinguish_formally_different_arrangements_of_the_same_material_quantity
    (E : Type)
    (first second : E)
    (amount placement : E → Nat)
    (sameMatter : amount first = amount second)
    (located : placement first ≠ placement second)
    : ¬ (∀ s t, amount s = amount t → placement s = placement t) := fun h => located (h first second sameMatter)

end Aquinas.Supplement
