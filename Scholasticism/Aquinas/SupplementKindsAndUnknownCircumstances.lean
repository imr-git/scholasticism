import Scholasticism.Aquinas.SupplementVisibilityAndBodilyAgency
import Scholasticism.Lombard.ResurrectionMemoryAndSuffragesArguments

namespace Aquinas.Supplement

/-- ST Suppl. 97.6, arg. 1 Augustine’s reservation about knowledge. -/
theorem known_and_unknown_characteristics_distinguish_species_only_if_they_are_the_specific_nature_itself
    (Kind : Type)
    (ordinary finalFire : Kind)
    (known : Kind → Prop)
    (species : Kind → Nat)
    (contrast : known ordinary ∧ ¬ known finalFire)
    (exhaustive : ∀ x y, species x = species y → known x → known y)
    : species ordinary ≠ species finalFire := fun h => contrast.2 (exhaustive _ _ h contrast.1)

/-- ST Suppl. 97.6, arg. 2 The fire described by Gregory. -/
theorem a_difference_in_required_fuel_separates_species_only_on_an_invariance_assumption
    (Kind : Type)
    (domestic finalFire : Kind)
    (sameSpecies : Kind → Kind → Prop)
    (needsFuel : Kind → Prop)
    (contrast : needsFuel domestic ∧ ¬ needsFuel finalFire)
    (invariance : ∀ x y, sameSpecies x y → needsFuel x → needsFuel y)
    : ¬ sameSpecies domestic finalFire := fun h => contrast.2 (invariance _ _ h contrast.1)

/-- ST Suppl. 97.6, arg. 3 The everlasting fire of Matthew. -/
theorem corruptibility_and_permanence_distinguish_species_if_corruptibility_is_invariant_within_the_species
    (Kind : Type)
    (thisFire thatFire : Kind)
    (species : Kind → Nat)
    (corruptible : Kind → Prop)
    (contrast : corruptible thisFire ∧ ¬ corruptible thatFire)
    (common : ∀ x y, species x = species y → corruptible x → corruptible y)
    : species thisFire ≠ species thatFire := fun h => contrast.2 (common _ _ h contrast.1)

/-- ST Suppl. 97.6, arg. 4 The extinguished light in Job. -/
theorem a_dark_instance_would_fall_outside_the_species_only_if_luminosity_were_unconditional
    (Kind : Type)
    (darkInstance : Kind)
    (fire luminous : Kind → Prop)
    (absence : ¬ luminous darkInstance)
    (nature : ∀ k, fire k → luminous k)
    : ¬ fire darkInstance := fun h => absence (nature _ h)

/-- ST Suppl. 97.6, s. c. 1 A comparison from the Topics. -/
theorem an_analogical_extension_of_aristotles_water_example_identifies_the_species_of_two_fires
    (Kind : Type)
    (ordinary finalFire : Kind)
    (isFire : Kind → Prop)
    (species : Kind → Nat)
    (pair : isFire ordinary ∧ isFire finalFire)
    (waterAnalogy : ∀ x y, isFire x → isFire y → species x = species y)
    : species ordinary = species finalFire := waterAnalogy _ _ pair.1 pair.2

/-- ST Suppl. 97.6, s. c. 2 Wisdom on the instruments of recompense. -/
theorem a_principle_of_correspondence_by_sensible_instruments_does_not_require_numerical_identity_of_every_instance
    (Kind : Type)
    (instrument counterpart : Kind)
    (sensible : Kind → Prop)
    (corresponds : Kind → Kind → Prop)
    (means : sensible instrument ∧ corresponds instrument counterpart)
    (rule : ∀ x y, sensible x → corresponds x y → sensible y)
    : sensible counterpart := rule _ _ means.1 means.2

/-- ST Suppl. 97.6, co. Nature of fire and material substrate. -/
theorem a_common_fire_nature_does_not_fix_the_matter_in_which_its_instances_are_found
    (Kind : Type)
    (proper ordinary : Kind)
    (fire admixed : Kind → Prop)
    (nature : fire proper ∧ fire ordinary)
    (substrates : ¬ admixed proper ∧ admixed ordinary)
    : proper ≠ ordinary ∧ fire proper ∧ fire ordinary := pure_and_admixed_instances_can_differ_while_both_fall_under_the_name_fire _ _ _ _ _ nature substrates

/-- ST Suppl. 97.6, ad 1 What Augustine leaves undisclosed. -/
theorem ignorance_of_substrate_and_knowledge_of_nature_can_be_consistent_with_two_distinct_objects_of_knowledge
    (Kind : Type)
    (nature substrate : Kind)
    (known : Kind → Prop)
    (extent : known nature ∧ ¬ known substrate)
    : nature ≠ substrate := fun h => extent.2 (h ▸ extent.1)

/-- ST Suppl. 97.6, ad 2 Alternatives about the substrate. -/
theorem a_disjunction_of_two_natural_material_conditions_can_remove_the_need_for_human_kindling_without_selecting_either_condition
    (properMatter intrinsicOther humanKindling : Prop)
    (unsettled : properMatter ∨ intrinsicOther)
    (properCase : properMatter → ¬ humanKindling)
    (otherCase : intrinsicOther → ¬ humanKindling)
    : ¬ humanKindling := unsettled.elim properCase otherCase

/-- ST Suppl. 97.6, ad 3 The analogy of the raised body. -/
theorem one_bodily_species_under_two_different_orders_is_a_counterexample_to_invariance_of_corruptibility
    (Kind : Type)
    (before after : Kind)
    (species : Kind → Nat)
    (corruptible : Kind → Prop)
    (identity : species before = species after)
    (change : corruptible before ∧ ¬ corruptible after)
    : ¬ (∀ x y, species x = species y → corruptible x → corruptible y) := fun h => change.2 (h _ _ identity change.1)

/-- ST Suppl. 97.6, ad 4 A medium that obscures light. -/
theorem one_nonluminous_instance_in_the_elemental_theory_blocks_luminosity_as_an_exceptionless_species_test
    (Kind : Type)
    (obscured : Kind)
    (fire shinesVisibly : Kind → Prop)
    (medium : fire obscured ∧ ¬ shinesVisibly obscured)
    : ¬ (∀ k, fire k → shinesVisibly k) := fun h => medium.2 (h _ medium.1)

/-- ST Suppl. 97.7, arg. 1 Job on removal from the world. -/
theorem being_outside_the_inhabited_world_entails_being_outside_the_universe_only_if_world_has_the_broader_scope
    (Kind : Type)
    (site : Kind)
    (underEarth inUniverse : Kind → Prop)
    (jobReading : ¬ inUniverse site)
    (inclusion : ∀ k, underEarth k → inUniverse k)
    : ¬ underEarth site := fun h => jobReading (inclusion _ h)

/-- ST Suppl. 97.7, arg. 2 Natural place and permanence. -/
theorem the_objection_against_a_permanent_underground_fire_requires_two_premises_of_elemental_physics
    (underground forced everlasting : Prop)
    (place : underground → forced)
    (naturalLaw : forced → ¬ everlasting)
    (perpetuity : everlasting)
    : ¬ underground := fun h => naturalLaw (place h) perpetuity

/-- ST Suppl. 97.7, arg. 3 The capacity of a subterranean place. -/
theorem a_capacity_objection_needs_a_bound_on_the_cavity_as_well_as_a_lower_bound_on_the_required_volume
    (available required : Nat)
    (holdsAll : Prop)
    (insufficient : available < required)
    (capacity : holdsAll → required ≤ available)
    : ¬ holdsAll := fun h => (Nat.not_le_of_lt insufficient) (capacity h)

/-- ST Suppl. 97.7, arg. 4 An instrument and a place. -/
theorem the_objection_from_wisdom_to_the_site_of_punishment_requires_a_premise_preserving_the_site_of_wrongdoing
    (Kind : Type)
    (offenseSite penaltySite : Kind)
    (above : Kind → Prop)
    (here : above offenseSite)
    (siteTransfer : penaltySite = offenseSite)
    : above penaltySite := siteTransfer.symm ▸ here

/-- ST Suppl. 97.7, s. c. 1 The underworld below. -/
theorem reading_isaiahs_below_as_a_spatial_relation_supports_the_proposed_location
    (Kind : Type)
    (place : Kind)
    (calledBelow underEarth : Kind → Prop)
    (isaiah : calledBelow place)
    (reading : ∀ k, calledBelow k → underEarth k)
    : underEarth place := reading _ isaiah

/-- ST Suppl. 97.7, s. c. 2 Gregory’s qualified remark. -/
theorem gregorys_absence_of_an_objection_supports_admissibility_on_a_weaker_standard_than_demonstration
    (blocked admissible demonstrated : Prop)
    (noObstacle : ¬ blocked)
    (permission : ¬ blocked → admissible)
    (uncertainty : ¬ demonstrated)
    : admissible ∧ ¬ demonstrated := ⟨permission noObstacle,uncertainty⟩

/-- ST Suppl. 97.7, s. c. 3 Jonah and the heart of the earth. -/
theorem a_heart_image_yields_a_central_location_only_if_the_analogy_preserves_the_relation_to_a_whole
    (Kind : Type)
    (heart site : Kind)
    (central : Kind → Prop)
    (imageOf : Kind → Kind → Prop)
    (organ : central heart)
    (gloss : imageOf site heart)
    (preserves : ∀ x y, imageOf x y → central y → central x)
    : central site := preserves _ _ gloss organ

/-- ST Suppl. 97.7, co. Augustine, Gregory and the limits of an inference. -/
theorem the_difference_between_a_fitting_location_and_certain_knowledge_is_kept_after_more_than_one_reason_for_fittingness
    (Kind : Type)
    (underEarth : Kind)
    (favored known : Kind → Prop)
    (congruity : favored underEarth)
    (reserved : ¬ known underEarth)
    : favored underEarth ∧ ¬ (∀ k, favored k → known k) := ⟨congruity,a_spatial_interpretation_can_be_preferred_without_certain_knowledge _ _ _ _ congruity reserved⟩

/-- ST Suppl. 97.7, ad 1 The scope of world in Job. -/
theorem exclusion_from_the_inhabited_world_is_compatible_with_inclusion_in_the_universe
    (Kind : Type)
    (site : Kind)
    (humanWorld inCosmos : Kind → Prop)
    (membership : inCosmos site ∧ ¬ humanWorld site)
    : ¬ (∀ k, ¬ humanWorld k → ¬ inCosmos k) := fun h => h _ membership.2 membership.1

/-- ST Suppl. 97.7, ad 2 The limits of the physical premise. -/
theorem a_rule_excluding_permanence_outside_natural_place_can_be_limited_to_the_existing_order_of_change
    (ordinaryOrder displaced permanent : Prop)
    (naturalLaw : ordinaryOrder → displaced → ¬ permanent)
    (caseGiven : displaced ∧ permanent)
    : ¬ ordinaryOrder := fun h => naturalLaw h caseGiven.1 caseGiven.2

/-- ST Suppl. 97.7, ad 3 What the capacity argument establishes. -/
theorem the_premise_of_sufficient_capacity_is_consistent_with_any_fixed_finite_number_of_occupants
    (count perPerson : Nat)
    : ∃ capacity : Nat, count * perPerson ≤ capacity := ⟨count*perPerson,Nat.le_refl _⟩

/-- ST Suppl. 97.7, ad 4 The ordinary reply and the printed alternative. -/
theorem preserving_the_principal_instruments_of_an_act_does_not_impose_an_equal_site_on_its_penalty
    (Kind : Type)
    (offense penalty : Kind)
    (instrument site : Kind → Nat)
    (sameMeans : instrument offense = instrument penalty)
    (differentSites : site offense ≠ site penalty)
    : ¬ (∀ x y, instrument x = instrument y → site x = site y) := fun h => differentSites (h _ _ sameMeans)

/-- Supplement 97.7 co. explicitly appeals to Lombard IV.44.6 (SCTA
    pl-l4d44c6-d1e133) for Augustine's reservation in City of God XX.16.
    Certifying one proposed site would supply the very knowledge in question. -/
theorem the_masters_reservation_on_certain_knowledge_allows_the_underground_site_to_remain_the_more_fitting_reading
    {Person Site : Type} (hearer : Person) (underEarth : Site)
    (knowsFire knowsLocation knowsKind specialDisclosure : Person → Prop)
    (favored certain : Site → Prop)
    (testimony : knowsFire hearer) (ordinary : ¬ specialDisclosure hearer)
    (place : ∀ p, knowsLocation p → specialDisclosure p)
    (kind : ∀ p, knowsKind p → specialDisclosure p)
    (identification : ∀ site, certain site → knowsLocation hearer)
    (grounds : favored underEarth) :
    (knowsFire hearer ∧ ¬ knowsKind hearer) ∧
      (favored underEarth ∧ ¬ certain underEarth) ∧ ¬ (∀ site, favored site → certain site) := by
  have reservation := Lombard.certainty_that_eternal_fire_is_revealed_does_not_by_itself_supply_knowledge_of_its_location_or_kind
    hearer knowsFire knowsLocation knowsKind specialDisclosure testimony ordinary place kind
  have unconfirmed : ¬ certain underEarth :=
    fun certainty => reservation.1.2.1 (identification underEarth certainty)
  have judgment := the_difference_between_a_fitting_location_and_certain_knowledge_is_kept_after_more_than_one_reason_for_fittingness
    Site underEarth favored certain grounds unconfirmed
  exact ⟨⟨reservation.1.1, reservation.1.2.2⟩, ⟨judgment.1, unconfirmed⟩, judgment.2⟩

end Aquinas.Supplement
