import Scholasticism.Aquinas.SupplementPlaceAndIndividuation

namespace Aquinas.Supplement

/-- ST Suppl. 83.5, arg. 1 The proposed inference from Eucharistic presence. -/
theorem whole_sacramental_presence_under_different_portions_does_not_itself_supply_a_local_size_rule
    (Person Kind : Type)
    (smallHost largeHost : Kind)
    (christ : Person)
    (presentUnder : Person → Kind → Prop)
    (underEach : ∀ h, presentUnder christ h)
    (portions : smallHost ≠ largeHost)
    : ∃ who, presentUnder who smallHost ∧ presentUnder who largeHost ∧ smallHost ≠ largeHost := Aquinas.Tertia.presence_in_each_portion_does_not_require_dividing_the_body_into_different_referents Kind Person smallHost largeHost christ presentUnder underEach portions

/-- ST Suppl. 83.5, arg. 2 A transfer from whole bodies to their parts. -/
theorem repeated_overlap_would_make_the_small_region_suffice_only_if_all_constituent_parts_could_overlap
    (Kind : Type)
    (first second : Kind)
    (inSmall : Kind → Prop)
    (allParts : ∀ k, inSmall k)
    (differentParts : first ≠ second)
    : inSmall first ∧ inSmall second ∧ first ≠ second := ⟨allParts _,allParts _,differentParts⟩

/-- ST Suppl. 83.5, arg. 3 Visibility and extent as proposed parallel cases. -/
theorem a_power_over_visibility_reaches_size_only_if_the_two_relations_are_controlled_in_the_same_way
    (Kind : Type)
    (visibility extent : Kind)
    (controlled : Kind → Prop)
    (appearing : controlled visibility)
    (analogy : controlled visibility → controlled extent)
    : controlled extent := analogy appearing

/-- ST Suppl. 83.5, s. c. 1 A body in a commensurate place. -/
theorem the_aristotelian_equality_of_bodily_and_local_extent_applies_to_a_locally_situated_body
    (Kind : Type)
    (body : Kind)
    (situated : Kind → Prop)
    (extent placeMeasure : Kind → Nat)
    (localPresence : situated body)
    (circumscription : ∀ x, situated x → placeMeasure x = extent x)
    : placeMeasure body = extent body := circumscription _ localPresence

/-- ST Suppl. 83.5, s. c. 2 What would an oversized proper place imply?. -/
theorem one_and_the_same_dimensional_measure_cannot_be_strictly_larger_than_itself
    (body place : Nat)
    (identity : place = body)
    : ¬ body < place ∧ ¬ place < body := by omega

/-- ST Suppl. 83.5, co. The first proposal changes quantity. -/
theorem moving_intrinsic_quantity_below_its_old_value_is_incompatible_with_its_preservation
    (oldSize newSize : Nat)
    (intrinsicChange : Prop)
    (unchanged : ¬ intrinsicChange)
    (magnitude : newSize ≠ oldSize → intrinsicChange)
    : newSize = oldSize ∧ ¬ newSize < oldSize := by
  have h : newSize = oldSize := Classical.byContradiction (fun v => unchanged (magnitude v))
  exact ⟨h,by omega⟩

/-- ST Suppl. 83.5, co. The second proposal collapses part positions. -/
theorem a_fixed_separation_of_bodily_extremes_gives_a_lower_bound_on_every_containing_interval
    (start finish innerLeft innerRight extent : Nat)
    (ends : innerLeft + extent = innerRight)
    (inside : start ≤ innerLeft ∧ innerRight ≤ finish)
    : extent ≤ finish - start ∧ ((start = innerLeft ∧ finish = innerRight) → finish - start = extent) := by omega

/-- ST Suppl. 83.5, ad 1 The qualification already proved for sacramental presence. -/
theorem nonlocal_sacramental_presence_supplies_no_instance_of_a_locally_shrunken_body
    (Kind : Type)
    (christ : Kind)
    (species localSite ownSize : Kind → Prop)
    (sacrament : species christ)
    (mode : ∀ k, species k → ¬ ownSize k)
    (place : ∀ k, localSite k → ownSize k)
    : ¬ (species christ ∧ localSite christ) := by
  have h := sacramental_presence_cannot_supply_the_counterexample_of_a_second_local_site Kind christ species localSite ownSize sacrament mode place
  exact fun k => h.2 k.2

/-- ST Suppl. 83.5, ad 2 Why the reductio about the largest body does not apply. -/
theorem a_container_shorter_than_the_required_separation_cannot_hold_both_ends_of_that_body
    (start finish innerLeft innerRight extent : Nat)
    (ends : innerLeft + extent = innerRight)
    (tooShort : finish - start < extent)
    : ¬ (start ≤ innerLeft ∧ innerRight ≤ finish) := fun inside => Nat.not_le_of_lt tooShort ((a_fixed_separation_of_bodily_extremes_gives_a_lower_bound_on_every_containing_interval _ _ _ _ _ ends inside).1)

/-- ST Suppl. 83.5, ad 3 An extrinsic effect and an intrinsic measure. -/
theorem a_change_in_the_effect_on_the_observer_need_not_change_the_bodys_own_measure
    (Kind : Type)
    (first second : Kind)
    (visible : Kind → Prop)
    (extent : Kind → Nat)
    (change : visible first ∧ ¬ visible second)
    (preserved : extent first = extent second)
    : ¬ (∀ x y, extent x = extent y → (visible x ↔ visible y)) := fun h => change.2 ((h _ _ preserved).mp change.1)

/-- ST Suppl. 83.6, arg. 1 Reading Gregory’s homily. -/
theorem gregorys_link_between_palpability_and_corruptibility_would_exclude_all_palpable_glorious_bodies_if_unrestricted
    (Kind : Type)
    (body : Kind)
    (palpable corruptible : Kind → Prop)
    (incorrupt : ¬ corruptible body)
    (universal : ∀ x, palpable x → corruptible x)
    : ¬ palpable body := fun h => incorrupt (universal _ h)

/-- ST Suppl. 83.6, arg. 2 Resistance to touch. -/
theorem a_failure_of_resistance_at_every_encounter_would_exclude_palpability
    (Kind : Type)
    (body : Kind)
    (tangibleResistance palpable : Kind → Prop)
    (absence : ¬ tangibleResistance body)
    (criterion : ∀ x, palpable x → tangibleResistance x)
    : ¬ palpable body := fun h => absence (criterion _ h)

/-- ST Suppl. 83.6, arg. 3 The alleged midpoint of all tangible qualities. -/
theorem absence_of_all_tactile_excess_would_remove_palpability_if_every_tangible_quality_required_such_excess
    (Kind : Type)
    (body : Kind)
    (excess tangible palpable : Kind → Prop)
    (balanced : ¬ excess body)
    (threshold : ∀ x, tangible x → excess x)
    (necessity : ∀ x, palpable x → tangible x)
    : ¬ palpable body := fun h => balanced (threshold _ (necessity _ h))

/-- ST Suppl. 83.6, s. c. 1 The invitation to touch the risen Christ. -/
theorem the_palpable_risen_christ_is_a_counterexample_to_an_unrestricted_rule_of_impalpability
    (Kind : Type)
    (christ : Kind)
    (risen palpable : Kind → Prop)
    (witness : risen christ ∧ palpable christ)
    : ¬ (∀ k, risen k → ¬ palpable k) := fun h => h _ witness.1 witness.2

/-- ST Suppl. 83.6, s. c. 2 Gregory’s report of Eutychius. -/
theorem the_attributed_eutychian_claim_excludes_a_palpable_risen_witness
    (Kind : Type)
    (christ : Kind)
    (risen palpable : Kind → Prop)
    (gospel : risen christ ∧ palpable christ)
    : ¬ (∀ k, risen k → ¬ palpable k) := the_palpable_risen_christ_is_a_counterexample_to_an_unrestricted_rule_of_impalpability Kind christ risen palpable gospel

/-- ST Suppl. 83.6, co. Why a tangible body need not be palpable. -/
theorem tangibility_and_resistance_characterize_palpability_while_air_shows_the_converse_from_tangibility_fails
    (Kind : Type)
    (air : Kind)
    (palpable tangible resists : Kind → Prop)
    (definitionRule : ∀ k, palpable k ↔ tangible k ∧ resists k)
    (airExample : tangible air ∧ ¬ resists air)
    : (∀ k, palpable k → tangible k) ∧ ¬ (∀ k, tangible k → palpable k) := ⟨fun k h => ((definitionRule k).mp h).1,fun h => airExample.2 (((definitionRule air).mp (h air airExample.1)).2)⟩

/-- ST Suppl. 83.6, co. The two encounters of Christ’s risen body. -/
theorem one_body_can_afford_palpation_in_one_encounter_and_no_resistance_in_another
    (Kind : Type)
    (touchEncounter passageEncounter : Kind)
    (tactile resists palpable : Kind → Prop)
    (offered : tactile touchEncounter ∧ resists touchEncounter)
    (passage : ¬ resists passageEncounter)
    (criterion : ∀ e, palpable e ↔ tactile e ∧ resists e)
    : palpable touchEncounter ∧ ¬ palpable passageEncounter ∧ touchEncounter ≠ passageEncounter := by
  have h := (criterion _).mpr offered
  exact ⟨h,fun p => passage (((criterion _).mp p).2),fun e => passage (e ▸ offered.2)⟩

/-- ST Suppl. 83.6, ad 1 The relevant source of incorruptibility. -/
theorem palpability_by_nature_and_incorruptibility_by_glory_can_belong_to_one_subject
    (Kind : Type)
    (body : Kind)
    (palpable vulnerableInNature actuallyCorruptible : Kind → Prop)
    (components : palpable body ∧ (palpable body → vulnerableInNature body))
    (glory : ¬ actuallyCorruptible body)
    : vulnerableInNature body ∧ ¬ (∀ k, palpable k → actuallyCorruptible k) := ⟨components.2 components.1,fun h => glory (h _ components.1)⟩

/-- ST Suppl. 83.6, ad 2 Answering the modal inference from nonresistance. -/
theorem one_possible_nonresisting_passage_is_compatible_with_an_available_act_of_palpation
    (Kind : Type)
    (touching passing : Kind)
    (tactile resists palpable : Kind → Prop)
    (offered : tactile touching ∧ resists touching)
    (passage : ¬ resists passing)
    (criterion : ∀ e, palpable e ↔ tactile e ∧ resists e)
    : (∃ e, ¬ palpable e) ∧ (∃ e, palpable e) := by
  have h := one_body_can_afford_palpation_in_one_encounter_and_no_resistance_in_another Kind touching passing tactile resists palpable offered passage criterion
  exact ⟨⟨passing,h.2.1⟩,⟨touching,h.1⟩⟩

/-- ST Suppl. 83.6, ad 3 A mean of proportion in each part. -/
theorem distinct_part_specific_optima_need_not_be_the_same_arithmetic_midpoint
    (first second midpoint : Nat)
    (individualMeans : first ≠ second)
    : ¬ (first = midpoint ∧ second = midpoint) := fun h => individualMeans (h.1.trans h.2.symm)

end Aquinas.Supplement
