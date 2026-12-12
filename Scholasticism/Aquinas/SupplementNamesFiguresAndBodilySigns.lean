import Scholasticism.Aquinas.SupplementRelativeAndAbsolutePrecedence

namespace Aquinas.Supplement

/-- ST Suppl. 97.1, arg. 1 The single word in Matthew. -/
theorem a_single_named_penalty_excludes_others_only_if_matthews_list_is_exhaustive
    (Kind : Type)
    (fire : Kind)
    (penalty named : Kind → Prop)
    (mention : ∀ k, named k → k = fire)
    (exhaustive : ∀ k, penalty k → named k)
    : ∀ k, penalty k → k = fire := fun k h => mention _ (exhaustive _ h)

/-- ST Suppl. 97.1, arg. 2 The testing fire of 1 Corinthians. -/
theorem a_shared_name_for_purgatorial_and_final_penalties_carries_exclusivity_only_with_a_transfer_of_kinds
    (Kind : Type)
    (fire : Kind)
    (purgatorial finalPenalty : Kind → Prop)
    (test : ∀ k, purgatorial k → k = fire)
    (analogy : ∀ k, finalPenalty k → purgatorial k)
    : ∀ k, finalPenalty k → k = fire := fun k h => test _ (analogy _ h)

/-- ST Suppl. 97.1, arg. 3 Alternation and respite. -/
theorem the_exclusion_of_relief_entails_uniformity_only_if_every_change_of_penalty_gives_relief
    (Kind : Type)
    (changes relieved : Kind → Prop)
    (compensation : ∀ k, changes k → relieved k)
    (condition : ∀ k, ¬ relieved k)
    : ∀ k, ¬ changes k := fun k h => condition _ (compensation _ h)

/-- ST Suppl. 97.1, s. c. 1 The psalm’s enumeration. -/
theorem treating_the_psalms_sulfur_as_a_distinct_member_of_its_list_blocks_exclusivity_of_fire
    (Kind : Type)
    (fire sulfur : Kind)
    (signifiesPenalty : Kind → Prop)
    (items : signifiesPenalty fire ∧ signifiesPenalty sulfur)
    (distinct : sulfur ≠ fire)
    : ¬ (∀ k, signifiesPenalty k → k = fire) := fun h => distinct (h _ items.2)

/-- ST Suppl. 97.1, s. c. 2 Snow and excessive heat. -/
theorem jobs_two_temperature_terms_supply_a_pair_of_distinct_conditions_under_the_reading_proposed
    (Kind : Type)
    (snow heat : Kind)
    (described : Kind → Prop)
    (passage : described snow ∧ described heat)
    (extremes : snow ≠ heat)
    : ∃ x y, x ≠ y ∧ described x ∧ described y := ⟨snow,heat,extremes,passage⟩

/-- ST Suppl. 97.1, co. Two reasons for plurality. -/
theorem a_manifold_attachment_and_the_corresponding_plurality_of_penalties_require_a_distinction_preserving_correspondence
    (Kind : Type)
    (one two : Kind)
    (attached : Kind → Prop)
    (recompense : Kind → Kind)
    (penal : Kind → Prop)
    (many : attached one ∧ attached two ∧ one ≠ two)
    (assigns : ∀ k, attached k → penal (recompense k))
    (separates : ∀ x y, recompense x = recompense y → x = y)
    : ∃ x y, x ≠ y ∧ penal x ∧ penal y := ⟨recompense one,recompense two,fun h => many.2.2 (separates _ _ h),assigns _ many.1,assigns _ many.2.1⟩

/-- ST Suppl. 97.1, ad 1 Naming by the most active example. -/
theorem the_figurative_use_of_fire_for_vehemence_allows_another_affliction_to_fall_under_its_name
    (Kind : Type)
    (fire other : Kind)
    (severe namedFire : Kind → Prop)
    (otherCase : severe other ∧ other ≠ fire)
    (usage : ∀ k, severe k → namedFire k)
    : ∃ k, namedFire k ∧ k ≠ fire := ⟨other,usage _ otherCase.1,otherCase.2⟩

/-- ST Suppl. 97.1, ad 2 The work of purification. -/
theorem different_ends_of_purification_and_final_penalty_block_the_objections_transfer_of_instruments
    (Kind : Type)
    (purgatory finalState : Kind)
    (purifies : Kind → Prop)
    (firstPurpose : purifies purgatory)
    (secondPurpose : ¬ purifies finalState)
    : purgatory ≠ finalState := fun eq => secondPurpose (eq ▸ firstPurpose)

/-- ST Suppl. 97.1, ad 3 Intentional reception and bodily equilibrium. -/
theorem a_change_of_sensible_objects_can_bring_pain_without_the_material_rebalancing_that_would_relieve_it
    (Kind : Type)
    (event : Kind)
    (firstMoves corrupts : Prop)
    (secondary alters receives disproportionate pains restores : Kind → Prop)
    (stopped : ¬ firstMoves)
    (depends : ∀ k, secondary k → firstMoves)
    (causes : ∀ k, alters k → secondary k)
    (endOfChange : corrupts → (∃ k, alters k))
    (reception : receives event ∧ disproportionate event)
    (affliction : ∀ k, receives k → disproportionate k → pains k)
    (readjustment : ∀ k, restores k → alters k)
    : pains event ∧ ¬ restores event := by
  obtain ⟨_,still,pain⟩ := the_cessation_of_material_alteration_leaves_intentional_reception_and_felt_affliction_logically_available _ _ _ _ _ _ _ _ _ stopped depends causes endOfChange reception affliction
  exact ⟨pain,fun h => still (readjustment _ h)⟩

/-- ST Suppl. 97.2, arg. 1 Judith and Ecclesiasticus. -/
theorem assigning_the_worm_to_flesh_leads_to_a_material_worm_only_under_an_exclusive_causal_rule
    (Kind : Type)
    (worm : Kind)
    (affectsFlesh material : Kind → Prop)
    (text : affectsFlesh worm)
    (exclusion : ∀ k, affectsFlesh k → material k)
    : material worm := exclusion _ text

/-- ST Suppl. 97.2, arg. 2 Augustine’s paired description. -/
theorem a_shared_description_as_penalty_of_the_flesh_determines_materiality_only_with_the_same_exclusion
    (Kind : Type)
    (fire worm : Kind)
    (bodilyPenalty material : Kind → Prop)
    (pair : bodilyPenalty fire ∧ bodilyPenalty worm)
    (rule : ∀ k, bodilyPenalty k → material k)
    : material fire ∧ material worm := ⟨rule _ pair.1,rule _ pair.2⟩

/-- ST Suppl. 97.2, s. c. 1 City of God on fire and worm. -/
theorem augustines_three_interpretations_are_distinguished_by_what_they_assign_to_body_and_soul

    : ((true,false) : Bool × Bool) ≠ (true,true) ∧ ((true,false) : Bool × Bool) ≠ (false,false) := by decide

/-- ST Suppl. 97.2, co. Why the worm is read as remorse. -/
theorem excluding_the_animal_by_the_prior_incorruption_criterion_leaves_the_identification_with_remorse_an_exegetical_step
    (Kind : Type)
    (worm remorse : Kind)
    (whole parts form renewed fitsImage : Kind → Prop)
    (selection : ∀ k, renewed k → whole k ∨ parts k ∨ form k)
    (loss : ¬ whole worm ∧ ¬ parts worm ∧ ¬ form worm)
    (analogy : fitsImage remorse)
    : ¬ renewed worm ∧ fitsImage remorse := ⟨a_kind_corruptible_in_whole_parts_and_form_fails_all_three_routes_to_incorruption _ _ _ _ _ _ selection loss,analogy⟩

/-- ST Suppl. 97.2, ad 1 Two readings of flesh. -/
theorem either_a_transferred_name_or_an_indirect_bodily_effect_can_explain_the_reference_to_flesh
    (transferred indirect verse literalAnimal : Prop)
    (options : transferred ∨ indirect)
    (first : transferred → verse)
    (second : indirect → verse)
    (exclusion : ¬ literalAnimal)
    : verse ∧ ¬ literalAnimal := ⟨options.elim first second,exclusion⟩

/-- ST Suppl. 97.2, ad 2 The scope of Augustine’s comparison. -/
theorem preferring_one_reading_to_a_second_does_not_make_it_the_best_among_three
    (allSpiritual allMaterial mixed : Nat)
    (pair : allSpiritual < allMaterial)
    (third : allMaterial < mixed)
    : allSpiritual < mixed ∧ ¬ mixed ≤ allMaterial := ⟨Nat.lt_trans pair third,Nat.not_le_of_lt third⟩

/-- ST Suppl. 97.3, arg. 1 The gloss on Luke 13. -/
theorem weeping_can_signify_bodily_resurrection_only_if_one_of_its_relevant_senses_presupposes_a_body
    (disturbance bodilyOperation resurrected : Prop)
    (weeping : disturbance)
    (organ : disturbance → bodilyOperation)
    (futureSubject : bodilyOperation → resurrected)
    : resurrected := futureSubject (organ weeping)

/-- ST Suppl. 97.3, arg. 2 The measure in Revelation 18. -/
theorem the_correspondence_with_an_outward_pleasure_requires_a_bodily_aspect_without_specifying_tears
    (pleasureIn pleasureOut sorrowIn sorrowOut : Prop)
    (past : pleasureIn ∧ pleasureOut)
    (inwardMatch : pleasureIn → sorrowIn)
    (outwardMatch : pleasureOut → sorrowOut)
    : sorrowIn ∧ sorrowOut := ⟨inwardMatch past.1,outwardMatch past.2⟩

/-- ST Suppl. 97.3, s. c. 1 A quantitative premise about tears. -/
theorem a_finite_stock_cannot_support_one_unit_of_unreplenished_loss_at_every_stage
    (stock : Nat → Nat)
    (budget : ∀ n, stock n + n ≤ stock 0)
    : False := by
  have bound := budget (stock 0 + 1)
  omega

/-- ST Suppl. 97.3, co. Two bodily senses of weeping. -/
theorem an_outward_disturbance_and_a_discharge_of_tears_have_different_conditions
    (distressed eyesDisturbed discharge generatedFluid : Prop)
    (state : distressed ∧ ¬ generatedFluid)
    (motion : distressed → eyesDisturbed)
    (supply : discharge → generatedFluid)
    : eyesDisturbed ∧ ¬ discharge := ⟨motion state.1,fun h => state.2 (supply h)⟩

/-- ST Suppl. 97.3, ad 1 Reconciling the three arguments. -/
theorem the_joint_reply_uses_bodily_disturbance_for_the_gloss_and_excludes_fluid_loss_for_the_counterargument
    (distress movement tears fluid : Prop)
    (conditions : distress ∧ ¬ fluid)
    (effect : distress → movement)
    (needsFluid : tears → fluid)
    : movement ∧ ¬ tears := an_outward_disturbance_and_a_discharge_of_tears_have_different_conditions _ _ _ _ conditions effect needsFluid

end Aquinas.Supplement
