import Scholasticism.Aquinas.SupplementNamesFiguresAndBodilySigns

import Scholasticism.Lombard.ResurrectionMemoryAndSuffragesArguments

import Scholasticism.Lombard.DegreesOfBeatitudeAndFinalWillArguments

namespace Aquinas.Supplement

/-- ST Suppl. 97.4, arg. 1 The light by which followers are seen. -/
theorem seeing_a_follower_in_gregorys_example_excludes_absolute_darkness_but_does_not_establish_clear_vision
    (Kind : Type)
    (follower : Kind)
    (seen clear : Kind → Prop)
    (light : Prop)
    (sight : seen follower)
    (requiresLight : ∀ k, seen k → light)
    (obscurity : ¬ clear follower)
    : light ∧ ¬ clear follower := ⟨requiresLight _ sight,obscurity⟩

/-- ST Suppl. 97.4, arg. 2 The visibility of one’s condition. -/
theorem seeing_ones_own_condition_requires_light_on_the_objections_theory_of_sight
    (Kind : Type)
    (condition : Kind)
    (seen afflicts : Kind → Prop)
    (light : Prop)
    (conditionSeen : seen condition ∧ afflicts condition)
    (medium : ∀ k, seen k → light)
    : light ∧ afflicts condition := ⟨medium _ conditionSeen.1,conditionSeen.2⟩

/-- ST Suppl. 97.4, arg. 3 The argument from the purpose of sight. -/
theorem restored_visual_capacity_entails_actual_light_only_if_the_capacity_must_be_exercised
    (capacity exercise light : Prop)
    (restoration : capacity)
    (noIdlePower : capacity → exercise)
    (medium : exercise → light)
    : light := medium (noIdlePower restoration)

/-- ST Suppl. 97.4, s. c. 1 Matthew, Gregory and Basil in one source paragraph. -/
theorem the_two_contrary_arguments_separate_the_sense_of_outer_darkness_from_the_power_attributed_to_flame
    (darkness luminous hot : Prop)
    (matthew : darkness)
    (gregory : darkness → ¬ luminous)
    (basil : hot)
    : hot ∧ ¬ luminous := ⟨basil,gregory matthew⟩

/-- ST Suppl. 97.4, co. Seeing in one respect and darkness in another. -/
theorem a_dimly_seen_distressing_object_is_consistent_with_no_object_being_seen_clearly
    (Kind : Type)
    (threat : Kind)
    (seen clear contrary distress : Kind → Prop)
    (dim : seen threat)
    (dark : ∀ k, ¬ clear k)
    (will : contrary threat)
    (response : ∀ k, seen k → contrary k → distress k)
    : (∃ k, seen k ∧ distress k) ∧ ¬ (∃ k, clear k) := ⟨⟨threat,dim,the_affective_effect_of_seeing_depends_on_the_object_seen _ _ _ _ _ dim will response⟩,fun ⟨k,h⟩ => dark _ h⟩

/-- ST Suppl. 97.4, ad 1 The joint solution on light. -/
theorem the_joint_answer_allows_actual_sight_while_denying_complete_illumination
    (Kind : Type)
    (objectSeen : Kind)
    (actual clear : Kind → Prop)
    (light : Prop)
    (exampleSeen : actual objectSeen ∧ ¬ clear objectSeen)
    (medium : ∀ k, actual k → light)
    : light ∧ ¬ (∀ k, actual k → clear k) := ⟨medium _ exampleSeen.1,fun h => exampleSeen.2 (h _ exampleSeen.1)⟩

/-- ST Suppl. 97.5, arg. 1 The sense of material in Damascene. -/
theorem damascenes_denial_of_materiality_excludes_a_corporeal_substance_only_under_a_substantial_reading
    (Kind : Type)
    (fire : Kind)
    (corporeal materialSubstance : Kind → Prop)
    (nature : ∀ k, corporeal k → materialSubstance k)
    (reading : ¬ materialSubstance fire)
    : ¬ corporeal fire := fun h => reading (nature _ h)

/-- ST Suppl. 97.5, arg. 2 Augustine’s opinion on place. -/
theorem a_spiritual_mode_of_presence_excludes_a_bodily_agent_only_with_a_rule_about_every_agent_at_that_place
    (spirituallyPresent bodilyAgent : Prop)
    (opinion : spirituallyPresent)
    (transfers : spirituallyPresent → ¬ bodilyAgent)
    : ¬ bodilyAgent := transfers opinion

/-- ST Suppl. 97.5, arg. 3 Physical disposition and moral desert. -/
theorem two_subjects_with_the_same_bodily_disposition_and_different_deserts_cannot_receive_one_response_determined_only_by_that_disposition
    (Person : Type)
    (one two : Person)
    (constitution penalty : Person → Nat)
    (same : constitution one = constitution two)
    (different : penalty one ≠ penalty two)
    : ¬ (∀ x y, constitution x = constitution y → penalty x = penalty y) := fun h => different (h _ _ same)

/-- ST Suppl. 97.5, s. c. 1 The Dialogues on corporeality. -/
theorem gregorys_inference_from_direct_suffering_of_bodies_requires_the_correspondence_of_agent_and_patient
    (Kind : Type)
    (fire : Kind)
    (actsOnBody corporeal : Kind → Prop)
    (bodily : actsOnBody fire)
    (proportion : ∀ k, actsOnBody k → corporeal k)
    : corporeal fire := a_literal_bodily_penalty_supplies_the_compilers_later_argument_for_corporeal_fire _ _ _ _ bodily proportion

/-- ST Suppl. 97.5, s. c. 2 The whole world in Wisdom. -/
theorem the_worlds_participation_in_wisdom_requires_a_corporeal_dimension_on_the_proposed_reading
    (worldParticipates corporealDimension fireInstrument : Prop)
    (wisdom : worldParticipates)
    (reading : worldParticipates → corporealDimension)
    (identification : corporealDimension → fireInstrument)
    : corporealDimension ∧ fireInstrument := ⟨reading wisdom,identification (reading wisdom)⟩

/-- ST Suppl. 97.5, co. Imagination and an appropriate organ. -/
theorem requiring_a_determinate_bodily_organ_excludes_the_dream_model_for_a_separated_soul_without_that_organ
    (Person : Type)
    (soul : Person)
    (imagining ownOrgan celestialOrgan : Person → Prop)
    (separated : ¬ ownOrgan soul)
    (required : ∀ p, imagining p → ownOrgan p)
    (alternative : celestialOrgan soul)
    : celestialOrgan soul ∧ ¬ imagining soul := ⟨alternative,fun h => separated (required _ h)⟩

/-- ST Suppl. 97.5, co. What the Sentences supplies. -/
theorem lombards_analogy_of_embodiment_blocks_a_blanket_exclusion_without_selecting_the_mode_of_infernal_agency
    (Person Kind : Type)
    (soul : Person)
    (livingBody : Kind)
    (incorporeal : Person → Prop)
    (corporeal : Kind → Prop)
    (boundTo : Person → Kind → Prop)
    (spirit : incorporeal soul)
    (body : corporeal livingBody)
    (union : boundTo soul livingBody)
    : ¬ (∀ s b, incorporeal s → corporeal b → ¬ boundTo s b) := (Lombard.the_incorporeal_souls_present_relation_to_a_body_rules_out_a_blanket_impossibility_of_bodily_affection_of_a_spirit soul livingBody incorporeal corporeal boundTo spirit body union).1

/-- ST Suppl. 97.5, ad 1 The substance and the effect. -/
theorem corporeality_of_substance_can_coexist_with_an_effect_not_produced_by_material_alteration
    (Kind : Type)
    (fire : Kind)
    (corporeal materiallyAlters : Kind → Prop)
    (substance : corporeal fire)
    (mode : ¬ materiallyAlters fire)
    : ¬ (∀ k, corporeal k → materiallyAlters k) := fun h => mode (h _ substance)

/-- ST Suppl. 97.5, ad 2 Two replies about Augustine’s wording. -/
theorem a_qualification_about_the_mode_of_presence_or_about_certainty_can_preserve_augustines_report_without_settling_the_substance
    (modal provisional decisiveExclusion : Prop)
    (alternatives : modal ∨ provisional)
    (scope : modal → ¬ decisiveExclusion)
    (status : provisional → ¬ decisiveExclusion)
    : ¬ decisiveExclusion := alternatives.elim scope status

/-- ST Suppl. 97.5, ad 3 The instrumental explanation. -/
theorem an_instrument_regulated_by_a_principal_agent_can_yield_different_degrees_at_the_same_natural_disposition
    (Person : Type)
    (first second : Person)
    (disposition assigned effect : Person → Nat)
    (physiology : disposition first = disposition second)
    (order : assigned first ≠ assigned second)
    (regulated : ∀ p, effect p = assigned p)
    : disposition first = disposition second ∧ effect first ≠ effect second := ⟨physiology,fun same => order ((regulated _).symm.trans (same.trans (regulated _)))⟩

/-- Supplement 97.4 co. transmits Scriptum IV.50 q.2 a.3 qc.4 co. (CT 23463).
    In comparing its account with Sentences IV.50.2, let each description supply
    its own premises about the bodily light available. -/
theorem the_masters_strict_opening_and_the_supplements_qualified_darkness_differ_about_bodily_light
    {Description Object : Type} (present strictCase restrictedCase : Description) (threat : Object)
    (mentalBlindness bodilyLight spiritualExclusion outerInStrictSense : Description → Prop)
    (seen clearlySeen : Description → Object → Prop) (contrary distressing : Object → Prop)
    (presentDisorder : mentalBlindness present) (daylight : bodilyLight present)
    (incomplete : ¬ spiritualExclusion present) (lombardsCase : outerInStrictSense strictCase)
    (lombardsOpening : ∀ d, outerInStrictSense d → ¬ bodilyLight d ∧ spiritualExclusion d)
    (dim : seen restrictedCase threat) (obscurity : ∀ o, ¬ clearlySeen restrictedCase o)
    (repugnant : contrary threat) (response : ∀ o, seen restrictedCase o → contrary o → distressing o)
    (medium : ∀ o, seen restrictedCase o → bodilyLight restrictedCase) :
    (spiritualExclusion strictCase ∧ ¬ bodilyLight strictCase) ∧
      ((∃ o, seen restrictedCase o ∧ distressing o) ∧ ¬ (∃ o, clearlySeen restrictedCase o)) ∧
      bodilyLight restrictedCase ∧ strictCase ≠ restrictedCase := by
  have opening := Lombard.present_blindness_of_mind_can_coexist_with_bodily_light_and_does_not_amount_to_the_complete_exclusion_in_the_opening_answer present strictCase mentalBlindness bodilyLight
    spiritualExclusion outerInStrictSense presentDisorder daylight incomplete lombardsCase lombardsOpening
  have answer := a_dimly_seen_distressing_object_is_consistent_with_no_object_being_seen_clearly
    Object threat (seen restrictedCase) (clearlySeen restrictedCase) contrary distressing dim obscurity repugnant response
  obtain ⟨witness, sight, _⟩ := answer.1
  have enough := medium witness sight
  have differs : strictCase ≠ restrictedCase := fun same => opening.2.1.1 (same ▸ enough)
  exact ⟨⟨opening.2.1.2, opening.2.1.1⟩, answer, enough, differs⟩

end Aquinas.Supplement
