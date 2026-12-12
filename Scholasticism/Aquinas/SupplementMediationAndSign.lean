import Scholasticism.Aquinas.SupplementEndAndOrigin

namespace Aquinas.Supplement

/-- ST Suppl. 76.1. Temporal delay as an objection (objection 1). -/
theorem an_interval_between_cause_and_effect_refutes_causality_only_under_the_objections_unqualified_immediacy_rule
    (causeTime effectTime : Nat)
    (isCause : Prop)
    (gap : causeTime < effectTime)
    (immediate : isCause → effectTime = causeTime)
    : ¬ isCause := by
  intro h
  have same := immediate h
  omega

/-- ST Suppl. 76.1. Another possible order (objection 2). -/
theorem an_alternative_route_to_an_effect_in_a_different_providential_order_refutes_the_necessity_of_one_route_across_all_orders
    (E : Type)
    (alternative : E)
    (effectOccurs usesThisCause : E → Prop)
    (possibleOrder : effectOccurs alternative ∧ ¬ usesThisCause alternative)
    : ¬ (∀ w, effectOccurs w → usesThisCause w) := fun h => possibleOrder.2 (h alternative possibleOrder.1)

/-- ST Suppl. 76.1. The exceptional position of the head (objection 3). -/
theorem a_rule_making_christ_cause_of_every_resurrection_including_his_own_is_incompatible_with_the_denial_of_self_causation
    (E : Type)
    (christ : E)
    (rises : E → Prop)
    (causes : E → E → Prop)
    (risen : rises christ)
    (noSelf : ¬ causes christ christ)
    : ¬ (∀ x, rises x → causes christ x) := fun h => noSelf (h christ risen)

/-- ST Suppl. 76.1. The likeness required in an effect (objection 4). -/
theorem absence_of_every_relevant_likeness_would_exclude_causality_if_causation_requires_a_relevant_likeness
    (E : Type)
    (wicked christ : E)
    (resembles derivesFrom : E → E → Prop)
    (noLikeness : ¬ resembles wicked christ)
    (maxim : ∀ x y, derivesFrom x y → resembles x y)
    : ¬ derivesFrom wicked christ := fun h => noLikeness (maxim wicked christ h)

/-- ST Suppl. 76.1. Firstfruits and firstborn (contrary argument 1). -/
theorem first_fruits_entails_causal_priority_only_under_the_added_metaphysical_rule_for_the_first_in_an_order
    (E : Type)
    (christ other : E)
    (first : E → Prop)
    (posteriorTo causes : E → E → Prop)
    (paulAndJohn : first christ ∧ posteriorTo other christ)
    (metaphysics : ∀ x y, first x → posteriorTo y x → causes x y)
    : causes christ other := metaphysics christ other paulAndJohn.1 paulAndJohn.2

/-- ST Suppl. 76.1. The comparison with justification in Romans 4:25 (contrary argument 2). -/
theorem the_a_fortiori_move_from_justification_to_bodily_rising_needs_the_articles_factor_of_greater_affinity
    (E : Type)
    (justification bodily : E)
    (causedByRising : E → Prop)
    (affinity : E → Nat)
    (romans4 : causedByRising justification)
    (closer : affinity justification ≤ affinity bodily)
    (inference : ∀ x y, causedByRising x → affinity x ≤ affinity y → causedByRising y)
    : causedByRising bodily := inference justification bodily romans4 closer

/-- ST Suppl. 76.1. First cause, proximate cause and exemplar (co.). -/
theorem a_common_principal_cause_and_a_mediating_risen_exemplar_supply_different_relations_to_a_single_restoration
    (E : Type)
    (divinity christ ourRising : E)
    (produces actsThrough resembles : E → E → Prop)
    (firstCause : produces divinity christ)
    (mediated : actsThrough divinity christ ∧ produces christ ourRising)
    (univocal : ∀ x y, produces x y → x = christ → resembles y x)
    (principal : ∀ d i e, actsThrough d i → produces i e → produces d e)
    : produces divinity ourRising ∧ resembles ourRising christ ∧ (∃ i, produces divinity i ∧ produces i ourRising) := ⟨principal divinity christ ourRising mediated.1 mediated.2,univocal christ ourRising mediated.2 rfl,⟨christ,firstCause,mediated.2⟩⟩

/-- ST Suppl. 76.1. Beginning a motion and completing its effect (reply 1). -/
theorem an_immediate_beginning_and_a_later_appointed_completion_are_consistent_in_a_mediated_effect
    (cause begins completion : Nat)
    (immediate : begins = cause)
    (appointed : begins < completion)
    : cause < completion ∧ begins = cause := by omega

/-- ST Suppl. 76.1. Providence and alternate orders (reply 2). -/
theorem actual_mediation_is_compatible_with_possible_direct_production_in_an_alternative_order
    (E : Type)
    (actual alternative : E)
    (hasEffect mediated : E → Prop)
    (chosen : hasEffect actual ∧ mediated actual)
    (openOrder : hasEffect alternative ∧ ¬ mediated alternative)
    : (∃ w, hasEffect w ∧ mediated w) ∧ ¬ (∀ w, hasEffect w → mediated w) := ⟨⟨actual,chosen⟩,fun h => openOrder.2 (h alternative openOrder.1)⟩

/-- ST Suppl. 76.1. Different relations to the common first cause (reply 3). -/
theorem immediate_reception_by_one_member_and_mediated_reception_by_another_do_not_imply_two_species
    (E : Type)
    (head member : E)
    (kind : E → Nat)
    (immediate : E → Prop)
    (common : kind head = kind member)
    (order : immediate head ∧ ¬ immediate member)
    : kind head = kind member ∧ ¬ (∀ x y, kind x = kind y → (immediate x ↔ immediate y)) := ⟨common,fun h => order.2 ((h head member common).mp order.1)⟩

/-- ST Suppl. 76.1. Natural life and grace after resurrection (reply 4). -/
theorem shared_immortal_life_suffices_for_the_claim_of_some_likeness_even_where_likeness_in_glory_is_absent
    (E : Type)
    (christ wicked : E)
    (immortal glory : E → Prop)
    (life : immortal christ ∧ immortal wicked)
    (contrast : glory christ ∧ ¬ glory wicked)
    : (immortal christ ∧ immortal wicked) ∧ ¬ (glory christ ↔ glory wicked) := ⟨life,fun h => contrast.2 (h.mp contrast.1)⟩

/-- ST Suppl. 76.2. Damascene on divine will, power and nod (objection 1). -/
theorem sufficiency_of_the_principal_agent_excludes_a_secondary_sign_only_if_secondary_agency_is_incompatible_with_that_sufficiency
    (sufficient instrument : Prop)
    (damascene : sufficient)
    (additional : sufficient → ¬ instrument)
    : ¬ instrument := additional damascene

/-- ST Suppl. 76.2. Hearing and the efficacy of the signal (objection 2). -/
theorem an_inaudible_subject_rules_out_a_signal_whose_entire_effect_requires_prior_hearing
    (E : Type)
    (deceased : E)
    (hears responds : E → Prop)
    (condition : ∀ x, responds x → hears x)
    (dead : ¬ hears deceased)
    : ¬ responds deceased := fun h => dead (condition deceased h)

/-- ST Suppl. 76.2. Restored sight and the gloss on Psalm 67:34 (objection 3). -/
theorem a_miraculously_bestowed_habit_can_have_natural_operations_without_every_instrumental_act_becoming_natural
    (E : Type)
    (seeing voice : E)
    (receivedPower naturalAct : E → Prop)
    (sight : receivedPower seeing ∧ naturalAct seeing)
    (signal : receivedPower voice ∧ ¬ naturalAct voice)
    : (∃ x, receivedPower x ∧ naturalAct x) ∧ ¬ (∀ x, receivedPower x → naturalAct x) := ⟨⟨seeing,sight⟩,fun h => signal.2 (h voice signal.1)⟩

/-- ST Suppl. 76.2. The trumpet of God in 1 Thessalonians 4 (contrary argument 1). -/
theorem the_pauline_trumpet_is_linked_to_resurrection_in_the_scene_without_specifying_the_physics_of_the_sign
    (E : Type)
    (advent : E)
    (trumpet rising : E → Prop)
    (paulineScene : trumpet advent ∧ rising advent)
    : ∃ t, trumpet t ∧ rising t := ⟨advent,paulineScene⟩

/-- ST Suppl. 76.2. John 5 and Lombard’s terminology (contrary argument 2). -/
theorem the_name_trumpet_can_refer_to_the_sons_vivifying_voice_under_lombards_identification
    (E : Type)
    (trumpet voice : E)
    (vivifies : E → Prop)
    (john : vivifies voice)
    (identification : voice = trumpet)
    : vivifies trumpet := identification ▸ john

/-- ST Suppl. 76.2. The sign connecting agent and effect (co.). -/
theorem either_an_audible_command_or_a_manifest_appearance_can_meet_the_requirement_for_a_public_bodily_sign_of_the_cause
    (E : Type)
    (sign : E)
    (audible manifest commands bodilySign : E → Prop)
    (readings : audible sign ∨ manifest sign)
    (heardAsCommand : ∀ x, audible x → commands x ∧ bodilySign x)
    (appearingAsCommand : ∀ x, manifest x → commands x ∧ bodilySign x)
    : commands sign ∧ bodilySign sign := readings.elim (heardAsCommand sign) (appearingAsCommand sign)

/-- ST Suppl. 76.2. Will, power, and ease of execution (reply 1). -/
theorem a_sign_communicating_a_will_can_be_an_instrument_of_execution_without_becoming_the_principal_power
    (E : Type)
    (sign agent : E)
    (communicates executes : E → E → Prop)
    (willing : E → Prop)
    (will : willing agent)
    (signal : communicates sign agent)
    (mechanism : ∀ s p, willing p → communicates s p → executes p s)
    : executes agent sign ∧ communicates sign agent := ⟨mechanism sign agent will signal,signal⟩

/-- ST Suppl. 76.2. An uttered sign and a later awareness (reply 2). -/
theorem an_apprehension_that_follows_awakening_cannot_be_the_prior_cause_of_that_same_awakening
    (sound awakening awareness : Nat)
    (order : sound ≤ awakening ∧ awakening < awareness)
    : ¬ awareness ≤ awakening ∧ sound < awareness := by omega

/-- ST Suppl. 76.2. A stable natural capacity and a transient instrumental power (reply 3). -/
theorem a_derivative_instrumental_capacity_does_not_meet_the_condition_for_a_new_standalone_natural_principle
    (E : Type)
    (voice : E)
    (completeNaturalPower derivative : E → Prop)
    (signal : derivative voice)
    (dependence : ∀ x, derivative x → ¬ completeNaturalPower x)
    : ¬ completeNaturalPower voice := dependence voice signal

/-- ST Suppl. 76.3. The original infusion as an analogy (objection 1). -/
theorem the_analogy_with_creation_excludes_an_angelic_act_of_infusing_the_soul_without_excluding_preparation_of_the_body
    (E : Type)
    (soulAction preparation : E)
    (angelic : E → Prop)
    (creation : ¬ angelic soulAction)
    (preparatory : angelic preparation)
    : soulAction ≠ preparation ∧ ¬ (∀ x, ¬ angelic x) := ⟨fun h => creation (h ▸ preparatory),fun h => h preparation preparatory⟩

/-- ST Suppl. 76.3. Virtues and Archangels (objection 2). -/
theorem assigning_miracles_to_one_angelic_order_would_exclude_another_order_only_if_the_commission_were_entirely_exclusive
    (E : Type)
    (archangel virtues : E)
    (serves : E → Prop)
    (different : archangel ≠ virtues)
    (exclusive : ∀ x, serves x → x = virtues)
    : ¬ serves archangel := fun h => different (exclusive archangel h)

/-- ST Suppl. 76.3. The voice of the Archangel (contrary argument 1). -/
theorem the_pauline_archangels_voice_supplies_an_instance_of_an_angelic_function_at_the_descent
    (E : Type)
    (archangel : E)
    (announces : E → Prop)
    (thessalonians : announces archangel)
    : ∃ x, announces x := ⟨archangel,thessalonians⟩

/-- ST Suppl. 76.3. Dividing the work by its immediate agent (co.). -/
theorem preparing_the_materials_is_a_ministerial_task_while_the_reunion_and_glorification_are_reserved_to_the_principal_agent
    (E : Type)
    (gather prepare reunite glorify : E)
    (physicalPreparation immediateDivine angelic : E → Prop)
    (material : physicalPreparation gather ∧ physicalPreparation prepare)
    (higher : immediateDivine reunite ∧ immediateDivine glorify)
    (distribution : ∀ x, physicalPreparation x → angelic x)
    (reservation : ∀ x, immediateDivine x → ¬ angelic x)
    : (angelic gather ∧ angelic prepare) ∧ (¬ angelic reunite ∧ ¬ angelic glorify) := ⟨⟨distribution gather material.1,distribution prepare material.2⟩,⟨reservation reunite higher.1,reservation glorify higher.2⟩⟩

/-- ST Suppl. 76.3. One voice and several ministries (reply 2). -/
theorem one_principal_minister_and_several_cooperators_can_share_an_assignment_without_each_being_its_principal
    (E : Type)
    (michael guardian : E)
    (chief cooperates serves : E → Prop)
    (michaelLeads : chief michael)
    (lowerService : cooperates guardian ∧ ¬ chief guardian)
    (chiefServes : ∀ x, chief x → serves x)
    (helpersServe : ∀ x, cooperates x → serves x)
    : (serves michael ∧ serves guardian) ∧ ¬ (∀ x, serves x → chief x) := ⟨⟨chiefServes michael michaelLeads,helpersServe guardian lowerService.1⟩,fun h => lowerService.2 (h guardian (helpersServe guardian lowerService.1))⟩

end Aquinas.Supplement
