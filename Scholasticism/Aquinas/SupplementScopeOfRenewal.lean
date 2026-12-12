import Scholasticism.Aquinas.SupplementRenewalAndInstrument

namespace Aquinas.Supplement

/-- ST Suppl. 74.4. The scope of Psalm 101:26–27 (objection 1). -/
theorem a_psalm_predicated_of_every_created_heaven_would_include_the_upper_heavens_under_the_objections_reading
    (E : Type)
    (upper : E)
    (madeByGod perishes : E → Prop)
    (scopeOfPsalm : ∀ x, madeByGod x → perishes x)
    (premise : madeByGod upper)
    : perishes upper := scopeOfPsalm upper premise

/-- ST Suppl. 74.4. The two names in 2 Peter 3:12 (objection 2). -/
theorem the_stellar_heavens_enter_the_petrine_argument_only_under_the_suggested_identification_of_its_two_groups
    (E : Type)
    (petrineHeavens stellar : E)
    (dissolved : E → Prop)
    (peter : dissolved petrineHeavens)
    (identification : petrineHeavens = stellar)
    : dissolved stellar := identification ▸ peter

/-- ST Suppl. 74.4. Fault and labor as proposed grounds (objection 3). -/
theorem either_of_two_adequate_obstacles_would_support_the_objections_demand_for_purification
    (E : Type)
    (upper : E)
    (bearsFault labours requiresCleansing : E → Prop)
    (proposed : bearsFault upper ∨ labours upper)
    (eitherGround : ∀ x, (bearsFault x ∨ labours x) → requiresCleansing x)
    : requiresCleansing upper := eitherGround upper proposed

/-- ST Suppl. 74.4. Receptivity as a causal prerequisite (contrary argument 1). -/
theorem an_action_that_requires_reception_of_a_foreign_impression_cannot_act_where_that_receptivity_is_absent
    (E : Type)
    (upper : E)
    (takesImpression purgedByElement : E → Prop)
    (medievalHeavens : ¬ takesImpression upper)
    (requiresReceptivity : ∀ x, purgedByElement x → takesImpression x)
    : ¬ purgedByElement upper := fun h => medievalHeavens (requiresReceptivity upper h)

/-- ST Suppl. 74.4. The flood analogy and relative height (contrary argument 2). -/
theorem the_floods_bound_excludes_a_higher_region_if_the_final_fire_shares_that_bound
    (floodLimit fireLimit upperHeight : Nat)
    (gloss : fireLimit = floodLimit)
    (noReach : floodLimit < upperHeight)
    : ¬ upperHeight ≤ fireLimit := by omega

/-- ST Suppl. 74.4. Intrinsic impediment and extrinsic motion (co.). -/
theorem a_mover_ceasing_to_move_can_remove_the_sole_extrinsic_obstacle_without_a_change_of_intrinsic_substance
    (E : Type)
    (high : E)
    (movement hasObstacle alteredSubstance : E → Prop)
    (stopped : ¬ movement high)
    (onlyObstacle : ∀ x, hasObstacle x → movement x)
    (intrinsic : ¬ alteredSubstance high)
    : ¬ hasObstacle high ∧ ¬ alteredSubstance high := ⟨fun h => stopped (onlyObstacle high h), intrinsic⟩

/-- ST Suppl. 74.4. Two possible readings of perishing (reply 1). -/
theorem the_end_of_motion_and_the_survival_of_the_heaven_moving_are_compatible_readings_of_perishing
    (E : Type)
    (high : E)
    (survives moves : E → Prop)
    (substance : survives high)
    (stillness : ¬ moves high)
    : ¬ (∀ x, survives x → moves x) := fun h => stillness (h high substance)

/-- ST Suppl. 74.4. Peter’s own earlier referent (reply 2). -/
theorem the_earlier_flood_reference_restricts_the_later_fire_reference_when_the_passage_preserves_its_subject
    (E : Type)
    (previous later : E)
    (affectedByFlood aerial : E → Prop)
    (referent : later = previous)
    (flood : affectedByFlood previous)
    (identification : ∀ x, affectedByFlood x → aerial x)
    : aerial later := referent.symm ▸ identification previous flood

/-- ST Suppl. 74.4. Service, time and the fallen angels (reply 3). -/
theorem an_expulsion_at_the_moment_of_fault_excludes_a_persisting_local_defilement_under_the_articles_residence_condition
    (departure faultTime : Nat)
    (persists : Prop)
    (prompt : departure = faultTime)
    (condition : persists → faultTime < departure)
    : ¬ persists := by
  intro h
  have later := condition h
  omega

/-- ST Suppl. 74.5. Bede’s distinction of two and two (objection 1). -/
theorem the_glosss_two_destroyed_elements_would_refute_universal_substantial_survival_if_destroyed_denoted_loss_of_substance
    (E : Type)
    (first second : E)
    (hasSubstance : E → Prop)
    (strongReading : ¬ hasSubstance first ∧ ¬ hasSubstance second)
    : ¬ (∀ e, hasSubstance e) := fun h => strongReading.1 (h first)

/-- ST Suppl. 74.5. Heaven, earth and sea in Revelation 21:1 (objection 2). -/
theorem identifying_sea_with_water_in_substance_is_the_step_needed_to_infer_the_absence_of_water_from_the_absence_of_the_sea
    (E : Type)
    (sea water : E)
    (remains : E → Prop)
    (negative : ¬ remains sea)
    (identity : sea = water)
    : ¬ remains water := fun h => negative (identity ▸ h)

/-- ST Suppl. 74.5. Transformation of the material (objection 3). -/
theorem assuming_that_every_subject_of_the_action_changes_kind_makes_every_purified_element_change_kind
    (E : Type)
    (air : E)
    (becomesMaterial changesKind : E → Prop)
    (purifiedByFire : becomesMaterial air)
    (proposedRule : ∀ x, becomesMaterial x → changesKind x)
    : changesKind air := proposedRule air purifiedByFire

/-- ST Suppl. 74.5. Is the best material whole homogeneous? (objection 4). -/
theorem a_unique_maximum_for_individual_nobility_need_not_be_the_maximum_for_the_perfection_of_the_whole
    (single diverse : Nat)
    (parts whole : Nat → Nat)
    (individual : parts diverse < parts single)
    (system : whole single < whole diverse)
    : ¬ (∀ x y, parts x < parts y → whole x < whole y) := by
  intro h
  have opposite := h diverse single individual
  omega

/-- ST Suppl. 74.5. Figure and substance in the Pauline gloss (contrary argument 1). -/
theorem passing_of_the_worlds_figure_does_not_imply_passing_of_the_substance_that_its_perfection_requires
    (E : Type)
    (element : E)
    (passingFigure presentSubstance : E → Prop)
    (gloss : passingFigure element)
    (perfection : presentSubstance element)
    : ∃ x, passingFigure x ∧ presentSubstance x := ⟨element, gloss, perfection⟩

/-- ST Suppl. 74.5. The earlier flood as comparison (contrary argument 2). -/
theorem preservation_of_substance_in_the_flood_transfers_to_the_final_purgation_only_with_the_particular_analogy_asserted
    (E : Type)
    (flood finalEvent : E)
    (preservesSubstance : E → Prop)
    (former : preservesSubstance flood)
    (analogy : preservesSubstance flood → preservesSubstance finalEvent)
    : preservesSubstance finalEvent := analogy former

/-- ST Suppl. 74.5. Three accounts of what endures (co.). -/
theorem the_perfection_of_a_whole_can_require_distinct_substantial_kinds_and_the_continued_proper_qualities_of_each
    (E : Type)
    (first second : E)
    (present properQuality : E → Prop)
    (kind : E → Nat)
    (completeParts : present first ∧ present second)
    (distinctKinds : kind first ≠ kind second)
    (naturalPerfection : ∀ e, present e → properQuality e)
    : (properQuality first ∧ properQuality second) ∧ ¬ (∀ e, present e → kind e = kind first) := ⟨⟨naturalPerfection first completeParts.1, naturalPerfection second completeParts.2⟩, fun h => distinctKinds (h second completeParts.2).symm⟩

/-- ST Suppl. 74.5. Two proposed identifications of Bede’s pair (reply 1). -/
theorem the_pair_ranked_highest_by_active_quality_can_differ_from_the_pair_ranked_highest_by_variation_of_motion
    (E : Type)
    (fire water air : E)
    (firstCriterion secondCriterion : E → Prop)
    (intensities : firstCriterion fire ∧ firstCriterion water)
    (movements : secondCriterion air ∧ secondCriterion water)
    (separation : ¬ secondCriterion fire)
    : (∃ x, firstCriterion x ∧ secondCriterion x) ∧ ¬ (∀ x, firstCriterion x → secondCriterion x) := ⟨⟨water, intensities.2, movements.2⟩, fun h => separation (h fire intensities.1)⟩

/-- ST Suppl. 74.5. Two readings of the sea (reply 2). -/
theorem loss_of_the_seas_waves_and_saltiness_does_not_entail_loss_of_the_substance_of_its_water
    (E : Type)
    (earlier later : E)
    (water waves salt : E → Prop)
    (endures : water earlier ∧ water later)
    (before : waves earlier ∧ salt earlier)
    (after : ¬ waves later ∧ ¬ salt later)
    : (∃ x, water x ∧ ¬ (waves x ∨ salt x)) ∧ (∃ x, water x ∧ waves x ∧ salt x) := ⟨⟨later, endures.2, fun h => h.elim after.1 after.2⟩, ⟨earlier, endures.1, before⟩⟩

/-- ST Suppl. 74.5. Iron retaining its species (reply 3). -/
theorem the_recovery_of_its_previous_condition_presupposes_a_persisting_subject_in_the_articles_iron_example
    (E : Type)
    (iron : E)
    (heated recovers kindPersists : E → Prop)
    (observed : heated iron ∧ recovers iron)
    (condition : ∀ x, recovers x → kindPersists x)
    : ∃ x, heated x ∧ kindPersists x := ⟨iron, observed.1, condition iron observed.2⟩

/-- ST Suppl. 74.5. Perfection distributed across kinds (reply 4). -/
theorem a_gain_for_each_isolated_part_is_compatible_with_a_loss_for_the_universe_through_uniformity
    (individualBefore individualAfter commonBefore commonAfter : Nat)
    (localGain : individualBefore < individualAfter)
    (wholeLoss : commonAfter < commonBefore)
    : individualBefore < individualAfter ∧ ¬ commonBefore ≤ commonAfter := by omega

/-- ST Suppl. 74.6. The inaccessible sphere (objection 1). -/
theorem under_the_flood_bound_the_ordinary_sphere_of_fire_is_outside_the_purified_extent
    (limit sphere : Nat)
    (higher : limit < sphere)
    : ¬ sphere ≤ limit := by omega

/-- ST Suppl. 74.6. The gloss’s epistemic qualification (objection 2). -/
theorem certainty_about_air_and_earth_and_uncertainty_about_water_do_not_yield_certainty_about_every_element
    (E : Type)
    (air earth water : E)
    (certain : E → Prop)
    (gloss : certain air ∧ certain earth)
    (doubtful : ¬ certain water)
    : (certain air ∧ certain earth) ∧ ¬ (∀ e, certain e) := ⟨gloss, fun h => doubtful (h water)⟩

/-- ST Suppl. 74.6. The place assigned to punishment (objection 3). -/
theorem a_permanently_defiled_place_is_a_counterexample_to_cleanliness_at_every_place
    (E : Type)
    (place : E)
    (withinElements defiled : E → Prop)
    (localized : withinElements place)
    (persists : defiled place)
    : ¬ (∀ x, withinElements x → ¬ defiled x) := fun h => h place localized persists

/-- ST Suppl. 74.6. Terrestrial paradise as a proposed exception (objection 4). -/
theorem a_place_beyond_the_proposed_extent_can_belong_to_earth_without_belonging_to_the_area_reached
    (E : Type)
    (paradise : E)
    (earthly reached : E → Prop)
    (bede : earthly paradise ∧ ¬ reached paradise)
    : ¬ (∀ x, earthly x → reached x) := fun h => bede.2 (h paradise bede.1)

/-- ST Suppl. 74.6. The four elements in Bede’s gloss (contrary argument 1). -/
theorem a_statement_about_each_represented_kind_does_not_require_reaching_every_part_of_every_kind
    (E : Type)
    (lower higher : E)
    (kind : E → Nat)
    (reached : E → Prop)
    (sameKind : kind lower = kind higher)
    (region : reached lower ∧ ¬ reached higher)
    : (∃ x, kind x = kind higher ∧ reached x) ∧ ¬ (∀ x, kind x = kind higher → reached x) := ⟨⟨lower, sameKind, region.1⟩, fun h => region.2 (h higher rfl)⟩

/-- ST Suppl. 74.6. A bounded region of purification (co.). -/
theorem the_shared_flood_extent_and_the_strictly_higher_top_of_the_elements_exclude_the_claim_that_every_region_is_reached
    (floodLimit fireLimit elementalTop : Nat)
    (reached : Nat → Prop)
    (bound : ∀ height, reached height → height ≤ fireLimit)
    (peter : fireLimit = floodLimit)
    (topAbove : floodLimit < elementalTop)
    : ¬ reached elementalTop ∧ ¬ (∀ height, height ≤ elementalTop → reached height) := by
  have outside : ¬ reached elementalTop := by
    intro h
    have low := bound elementalTop h
    omega
  exact ⟨outside, fun h => outside (h elementalTop (Nat.le_refl _))⟩

/-- ST Suppl. 74.6. The answer to the second objection (reply 1). -/
theorem a_capacity_to_clean_in_one_respect_does_not_confer_a_capacity_for_the_articles_final_goal
    (E : Type)
    (water : E)
    (ordinary finalFitness : E → Prop)
    (capacity : ordinary water ∧ ¬ finalFitness water)
    : ¬ (∀ x, ordinary x → finalFitness x) := fun h => capacity.2 (h water capacity.1)

/-- ST Suppl. 74.6. The answer to the third objection (reply 2). -/
theorem removal_from_one_habitation_can_leave_the_removed_condition_at_a_different_destination
    (E : Type)
    (abode destination : E)
    (holdsRefuse : E → Prop)
    (outcome : ¬ holdsRefuse abode ∧ holdsRefuse destination)
    : abode ≠ destination ∧ ¬ (∀ x, ¬ holdsRefuse x) := ⟨fun h => outcome.1 (h ▸ outcome.2), fun h => h destination outcome.2⟩

/-- ST Suppl. 74.6. The answer to the fourth objection (reply 3). -/
theorem an_offense_occurring_at_a_place_does_not_entail_its_becoming_a_residence_of_offenders
    (E : Type)
    (garden : E)
    (occurred homeOfOffenders : E → Prop)
    (episodic : occurred garden)
    (immediateExpulsion : ¬ homeOfOffenders garden)
    : ¬ (∀ x, occurred x → homeOfOffenders x) := fun h => immediateExpulsion (h garden episodic)

end Aquinas.Supplement
