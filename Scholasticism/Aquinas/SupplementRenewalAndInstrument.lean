import Scholasticism.Aquinas.SupplementSignsAndExpectation

namespace Aquinas.Supplement

/-- ST Suppl. 74.1. The meaning of clean in Acts 10:15 (objection 1). -/
theorem universal_creaturely_goodness_would_exclude_purification_only_if_every_candidate_were_intrinsically_evil
    (E : Type)
    (element : E)
    (good needsPurification : E → Prop)
    (creation : ∀ x, good x)
    (objection : ∀ x, needsPurification x → ¬ good x)
    : ¬ needsPurification element := fun h => objection element h (creation element)

/-- ST Suppl. 74.1. The subject of moral guilt (objection 2). -/
theorem the_exclusion_of_fault_from_elements_eliminates_only_a_purification_whose_object_is_the_elements_own_fault
    (E : Type)
    (element : E)
    (bearsFault needsExpiation : E → Prop)
    (incapacity : ¬ bearsFault element)
    (object : ∀ x, needsExpiation x → bearsFault x)
    : ¬ needsExpiation element := fun debt => incapacity (object element debt)

/-- ST Suppl. 74.1. The nobility of a mixed body (objection 3). -/
theorem removal_of_a_constituent_ranked_higher_on_the_objectors_single_scale_counts_as_loss_on_that_scale
    (simple mixed : Nat)
    (ranking : simple < mixed)
    : ¬ mixed ≤ simple := by omega

/-- ST Suppl. 74.1. The new heaven and earth of Revelation 21:1 (contrary argument 1). -/
theorem the_new_heaven_and_earth_require_a_prior_purification_under_the_authors_proposed_condition_for_renewal
    (E : Type)
    (earth heaven : E)
    (renewed purified : E → Prop)
    (apocalypse : renewed earth ∧ renewed heaven)
    (preparation : ∀ x, renewed x → purified x)
    : purified earth ∧ purified heaven := ⟨preparation earth apocalypse.1, preparation heaven apocalypse.2⟩

/-- ST Suppl. 74.1. The figure of this world in 1 Corinthians 7:31 (contrary argument 2). -/
theorem the_gloss_on_pauls_passing_figure_assigns_the_passing_to_a_specific_mode
    (E : Type)
    (presentFigure : E)
    (passesInConflagration passes : E → Prop)
    (gloss : passesInConflagration presentFigure)
    (mode : ∀ x, passesInConflagration x → passes x)
    : passes presentFigure := mode presentFigure gloss

/-- ST Suppl. 74.1. The two obstacles to renewal (co.). -/
theorem a_final_state_that_excludes_both_corruption_and_unsuitability_requires_the_removal_of_each_existing_obstacle
    (E : Type)
    (earlier renewed : E)
    (corruption unsuitable ready : E → Prop)
    (before : corruption earlier ∧ unsuitable earlier)
    (endState : ready renewed)
    (fitness : ∀ x, ready x → ¬ corruption x ∧ ¬ unsuitable x)
    : (corruption earlier ∧ ¬ corruption renewed) ∧ (unsuitable earlier ∧ ¬ unsuitable renewed) := ⟨⟨before.1, (fitness renewed endState).1⟩, ⟨before.2, (fitness renewed endState).2⟩⟩

/-- ST Suppl. 74.1. Goodness of a nature and its fit in a particular body (reply 1). -/
theorem a_good_component_can_be_unsuitable_for_another_good_whole_without_either_being_an_evil_substance
    (E : Type)
    (part whole : E)
    (good : E → Prop)
    (fits : E → E → Prop)
    (created : good part ∧ good whole)
    (mismatch : ¬ fits part whole)
    : ¬ (∀ p w, good p → good w → fits p w) := fun h => mismatch (h part whole created.1 created.2)

/-- ST Suppl. 74.1. Agent and site (reply 2). -/
theorem a_site_can_acquire_disqualification_from_anothers_fault_without_acquiring_culpability
    (E : Type)
    (person site : E)
    (culpable disqualified : E → Prop)
    (occursAt : E → E → Prop)
    (history : culpable person ∧ occursAt person site)
    (aftereffect : ∀ p s, culpable p → occursAt p s → disqualified s)
    (inanimate : ¬ culpable site)
    : disqualified site ∧ ¬ culpable site := ⟨aftereffect person site history.1 history.2, inanimate⟩

/-- ST Suppl. 74.1. Species, permanence and the composite human body (reply 3). -/
theorem opposite_rankings_by_species_and_by_duration_preclude_a_single_ranking_that_agrees_with_both
    (E : Type)
    (simple mixed : E)
    (species duration : E → Nat)
    (specificNobility : species simple < species mixed)
    (permanence : duration mixed < duration simple)
    : ¬ (∀ x y, species x < species y → duration x < duration y) := by
  intro h
  have lower := h simple mixed specificNobility
  omega

/-- ST Suppl. 74.2. The same purifier and patient (objection 1). -/
theorem irreflexivity_rules_out_a_token_purifying_itself_without_ruling_out_a_second_token_of_its_kind
    (E : Type)
    (purifies : E → E → Prop)
    (one other : E)
    (irreflexive : ∀ x, ¬ purifies x x)
    (acts : purifies one other)
    : one ≠ other := fun h => irreflexive other (h ▸ acts)

/-- ST Suppl. 74.2. The legal distinction among materials (objection 2). -/
theorem a_thing_cleansed_with_water_and_not_preserved_by_fire_is_a_counterexample_to_universal_preservation_by_fire
    (E : Type)
    (vessel : E)
    (washed survivesFire : E → Prop)
    (caseOfLaw : washed vessel ∧ ¬ survivesFire vessel)
    : ¬ (∀ x, washed x → survivesFire x) := fun h => caseOfLaw.2 (h vessel caseOfLaw.1)

/-- ST Suppl. 74.2. The work of distinction at creation (objection 3). -/
theorem sole_authorship_of_forms_at_creation_excludes_a_creature_as_originator_without_excluding_it_as_a_later_minister
    (E : Type)
    (creator servant : E)
    (givesForms : E → Prop)
    (soleAuthor : ∀ x, givesForms x → x = creator)
    (creature : servant ≠ creator)
    : ¬ givesForms servant := fun h => creature (soleAuthor servant h)

/-- ST Suppl. 74.2. Psalm 49:3–4 in its immediate context (contrary argument 1). -/
theorem the_psalms_fire_and_summons_to_judgment_are_read_of_one_occasion_only_under_the_contextual_identification
    (E : Type)
    (fireScene judicialScene : E)
    (mentionsFire summons : E → Prop)
    (textualEvents : mentionsFire fireScene ∧ summons judicialScene)
    (context : fireScene = judicialScene)
    : mentionsFire judicialScene ∧ summons judicialScene := ⟨context ▸ textualEvents.1, textualEvents.2⟩

/-- ST Suppl. 74.2. The language of 2 Peter 3:12 (contrary argument 2). -/
theorem the_elemental_dissolution_in_second_peter_supplies_an_instance_of_the_fire_described_in_the_prophecy
    (E : Type)
    (elements : E)
    (dissolvesInHeat : E → Prop)
    (peter : dissolvesInHeat elements)
    : ∃ x, dissolvesInHeat x := ⟨elements, peter⟩

/-- ST Suppl. 74.2. Three tests of fittingness (co.). -/
theorem the_proposed_medium_meets_each_of_the_three_requirements_by_distinct_properties_attributed_to_it_in_the_article
    (E : Type)
    (fire : E)
    (bright resistsMixture remoteFromUse fitsGlory separates lessAffected : E → Prop)
    (traits : bright fire ∧ resistsMixture fire ∧ remoteFromUse fire)
    (analogy : ∀ x, bright x → fitsGlory x)
    (activity : ∀ x, resistsMixture x → separates x)
    (distance : ∀ x, remoteFromUse x → lessAffected x)
    : fitsGlory fire ∧ separates fire ∧ lessAffected fire := ⟨analogy fire traits.1, activity fire traits.2.1, distance fire traits.2.2⟩

/-- ST Suppl. 74.2. Proper and extraneous matter (reply 1). -/
theorem pure_and_admixed_instances_can_differ_while_both_fall_under_the_name_fire
    (E : Type)
    (proper household : E)
    (fire admixed : E → Prop)
    (commonNature : fire proper ∧ fire household)
    (contrast : ¬ admixed proper ∧ admixed household)
    : proper ≠ household ∧ fire proper ∧ fire household := ⟨fun h => contrast.1 (h ▸ contrast.2), commonNature⟩

/-- ST Suppl. 74.2. The different purposes of the flood and final purgation (reply 2). -/
theorem an_instrument_that_serves_one_purpose_of_an_earlier_purification_can_fail_to_serve_the_additional_purpose_of_a_later_one
    (E : Type)
    (water fire : E)
    (addressesFault separatesMixture : E → Prop)
    (earlier : addressesFault water)
    (additional : ¬ separatesMixture water)
    (later : addressesFault fire ∧ separatesMixture fire)
    : (addressesFault water ∧ ¬ (addressesFault water ∧ separatesMixture water)) ∧ (addressesFault fire ∧ separatesMixture fire) := ⟨⟨earlier, fun h => additional h.2⟩, later⟩

/-- ST Suppl. 74.2. Giving form and ministering to restoration (reply 3). -/
theorem an_agent_can_restore_an_existing_form_without_belonging_to_the_class_that_originally_confers_forms
    (E : Type)
    (createdAgent : E)
    (restores originates : E → Prop)
    (restoration : restores createdAgent)
    (limitation : ¬ originates createdAgent)
    : ¬ (∀ x, restores x → originates x) := fun h => limitation (h createdAgent restoration)

/-- ST Suppl. 74.3. The equivocation between species and individual (objection 1). -/
theorem a_destructive_relation_can_be_irreflexive_while_relating_two_objects_of_one_species
    (E : Type)
    (greater lesser : E)
    (destroys : E → E → Prop)
    (kind : E → Nat)
    (consumption : destroys greater lesser)
    (noSelf : ∀ x, ¬ destroys x x)
    (kindred : kind greater = kind lesser)
    : greater ≠ lesser ∧ kind greater = kind lesser := ⟨fun h => noSelf lesser (h ▸ consumption), kindred⟩

/-- ST Suppl. 74.3. From operation to power and nature (objection 2). -/
theorem difference_of_observed_operation_entails_difference_of_species_only_if_the_power_is_necessary_within_each_species
    (E : Type)
    (ordinary finalFire : E)
    (power : E → Prop)
    (kind : E → Nat)
    (contrast : ¬ power ordinary ∧ power finalFire)
    (objectorsRule : ∀ x y, kind x = kind y → (power x ↔ power y))
    : kind ordinary ≠ kind finalFire := fun h => contrast.1 ((objectorsRule ordinary finalFire h).mpr contrast.2)

/-- ST Suppl. 74.3. Natural motion in the article’s physics (objection 3). -/
theorem different_movements_entail_different_kinds_only_if_every_movement_follows_species_alone
    (E : Type)
    (common finalFire : E)
    (kind movement : E → Nat)
    (motions : movement common ≠ movement finalFire)
    (rule : ∀ x y, kind x = kind y → movement x = movement y)
    : kind common ≠ kind finalFire := fun h => motions (rule common finalFire h)

/-- ST Suppl. 74.3. Augustine on the passing world-figure (contrary argument 1). -/
theorem augustines_language_of_worldly_fires_supports_the_stated_kind_under_the_glosss_reading
    (E : Type)
    (conflagration : E)
    (worldly ordinaryKind : E → Prop)
    (augustine : worldly conflagration)
    (gloss : ∀ x, worldly x → ordinaryKind x)
    : ordinaryKind conflagration := gloss conflagration augustine

/-- ST Suppl. 74.3. Two interventions using familiar media (contrary argument 2). -/
theorem the_comparison_of_flood_and_conflagration_needs_a_premise_transferring_natural_kind_across_the_analogy
    (E : Type)
    (flood finalEvent : E)
    (hasOrdinaryMedium : E → Prop)
    (parallel : E → E → Prop)
    (floodWater : hasOrdinaryMedium flood)
    (peter : parallel flood finalEvent)
    (comparison : ∀ x y, parallel x y → hasOrdinaryMedium x → hasOrdinaryMedium y)
    : hasOrdinaryMedium finalEvent := comparison flood finalEvent peter floodWater

/-- ST Suppl. 74.3. Three accounts of generation and one question about species (co.). -/
theorem incompatibility_with_a_publicly_computable_date_excludes_the_proposed_regular_astronomical_cause_without_changing_the_kind_of_the_medium
    (E : Type)
    (finalEvent : E)
    (regularAstronomical computableDate ordinaryMedium : E → Prop)
    (predictability : ∀ e, regularAstronomical e → computableDate e)
    (hiddenTime : ¬ computableDate finalEvent)
    (commonMedium : ordinaryMedium finalEvent)
    : ¬ regularAstronomical finalEvent ∧ ordinaryMedium finalEvent := ⟨fun h => hiddenTime (predictability finalEvent h), commonMedium⟩

/-- ST Suppl. 74.3. Numerical distinction within a single species (reply 1). -/
theorem one_instance_can_take_away_the_material_support_of_another_without_changing_their_common_species
    (E : Type)
    (stronger weaker : E)
    (kind : E → Nat)
    (losesFuel ceases : E → Prop)
    (same : kind stronger = kind weaker)
    (removal : losesFuel weaker)
    (dependence : ∀ x, losesFuel x → ceases x)
    : kind stronger = kind weaker ∧ ceases weaker := ⟨same, dependence weaker removal⟩

/-- ST Suppl. 74.3. The instrument and the principal agent (reply 2). -/
theorem a_received_capacity_breaks_the_inference_from_every_different_operation_to_a_different_essence
    (E : Type)
    (hotWater coldWater : E)
    (kind : E → Nat)
    (heats : E → Prop)
    (sameEssence : kind hotWater = kind coldWater)
    (borrowedActivity : heats hotWater ∧ ¬ heats coldWater)
    : ¬ (∀ x y, kind x = kind y → (heats x ↔ heats y)) := fun h => borrowedActivity.2 ((h hotWater coldWater sameEssence).mp borrowedActivity.1)

/-- ST Suppl. 74.3. Natural direction and the material acted upon (reply 3). -/
theorem spatial_direction_can_vary_with_the_material_acting_as_patient_without_a_change_in_nature
    (E : Type)
    (first second : E)
    (kind position direction : E → Nat)
    (nature : kind first = kind second)
    (orientation : ∀ x, direction x = position x)
    (differentSites : position first ≠ position second)
    : kind first = kind second ∧ direction first ≠ direction second := ⟨nature, fun h => differentSites ((orientation first).symm.trans (h.trans (orientation second)))⟩

end Aquinas.Supplement
