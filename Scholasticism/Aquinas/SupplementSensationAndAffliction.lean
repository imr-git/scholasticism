import Scholasticism.Aquinas.SupplementSubjectAndPower

namespace Aquinas.Supplement

/-- ST Suppl. 70.2. The passage on affection according to merits (objection 1). -/
theorem being_affected_through_an_earlier_sensory_act_need_not_make_the_present_affection_an_act_of_that_sense
    (E : Type)
    (later : E)
    (consequentOnPastSensation elicitedBySenseNow : E → Prop)
    (replyReading : consequentOnPastSensation later ∧ ¬ elicitedBySenseNow later)
    : ¬ (∀ a, consequentOnPastSensation a → elicitedBySenseNow a) := fun h => replyReading.2 (h later replyReading.1)

/-- ST Suppl. 70.2. What acting without body can mean (objection 2). -/
theorem the_absence_of_external_stimulation_at_an_act_of_fear_does_not_establish_absence_of_all_bodily_change
    (E : Type)
    (fear : E)
    (externalStimulus bodilyMotion : E → Prop)
    (distinction : ¬ externalStimulus fear ∧ bodilyMotion fear)
    : ¬ (∀ x, ¬ externalStimulus x → ¬ bodilyMotion x) := fun h => h fear distinction.1 distinction.2

/-- ST Suppl. 70.2. The question about images in Genesis ad litteram (objection 3). -/
theorem an_image_seen_in_sleep_is_a_counterpart_for_separated_knowledge_only_if_the_analogy_preserves_its_mode_of_cognition
    (E : Type)
    (dream separate : E)
    (likenessPresent usesOrganicImagination : E → Prop)
    (common : likenessPresent dream ∧ likenessPresent separate)
    (modes : usesOrganicImagination dream ∧ ¬ usesOrganicImagination separate)
    : (¬ (∀ x, likenessPresent x → usesOrganicImagination x)) ∧ dream ≠ separate := ⟨fun h => modes.2 (h separate common.2), fun h => modes.2 (h ▸ modes.1)⟩

/-- ST Suppl. 70.2. The rich man in Luke 16:25 (objection 4). -/
theorem the_command_to_remember_does_not_settle_which_kind_of_memory_accounts_for_it
    (E : Type)
    (richMan : E)
    (remembers usesSenseMemory : E → Prop)
    (lukeAndReply : remembers richMan ∧ ¬ usesSenseMemory richMan)
    : ¬ (∀ p, remembers p → usesSenseMemory p) := fun h => lukeAndReply.2 (h richMan lukeAndReply.1)

/-- ST Suppl. 70.2. Affect attributed to separated souls (objection 5). -/
theorem the_language_of_joy_and_grief_can_apply_without_the_organic_motion_of_the_sensory_appetite
    (E : Type)
    (separated : E)
    (rejoices hasOrganicPassion : E → Prop)
    (faithReading : rejoices separated ∧ ¬ hasOrganicPassion separated)
    : ¬ (∀ s, rejoices s → hasOrganicPassion s) := fun h => faithReading.2 (h separated faithReading.1)

/-- ST Suppl. 70.2. The common act of soul and body (contrary argument 1). -/
theorem the_need_for_a_bodily_organ_rules_out_actual_exercise_of_a_sensory_operation_in_complete_separation
    (E : Type)
    (separated : E)
    (canSense hasOrgan : E → Prop)
    (organic : ∀ s, canSense s → hasOrgan s)
    (separation : ¬ hasOrgan separated)
    : ¬ canSense separated := fun h => separation (organic separated h)

/-- ST Suppl. 70.2. Aristotle on recollection and love (contrary argument 2). -/
theorem aristotles_exclusion_of_recollection_and_love_supports_a_broader_exclusion_only_in_their_sensory_sense
    (E : Type)
    (recollection love : E)
    (sensory exercisedApart : E → Prop)
    (classified : sensory recollection ∧ sensory love)
    (dependence : ∀ a, sensory a → ¬ exercisedApart a)
    : ¬ exercisedApart recollection ∧ ¬ exercisedApart love := ⟨dependence recollection classified.1, dependence love classified.2⟩

theorem the_subject_criterion_from_the_previous_article_rules_out_separated_sight_and_hearing_under_an_act_requires_power_rule
    (exercised : FacultyInSupplement → Prop)
    (actRequiresPower : ∀ f, exercised f → survivesAsActualFaculty f) :
    ¬ exercised .sight ∧ ¬ exercised .hearing := by
  obtain ⟨sight, hearing, _⟩ :=
    the_proper_subject_of_an_operation_distinguishes_actual_persistence_from_persistence_in_its_root
  exact ⟨fun act => sight (actRequiresPower _ act), fun act => hearing (actRequiresPower _ act)⟩

/-- ST Suppl. 70.2. A disputed attribution and a conditional reading (reply 1). -/
theorem a_past_sensory_act_can_ground_a_present_affection_when_no_current_sensory_act_elicits_it
    (E : Type)
    (past now : E)
    (bodilySensoryAct elicitedBySense : E → Prop)
    (grounds : E → E → Prop)
    (merit : bodilySensoryAct past ∧ grounds past now)
    (separated : ¬ elicitedBySense now)
    : ∃ cause, bodilySensoryAct cause ∧ grounds cause now ∧ ¬ elicitedBySense now := ⟨past, merit.1, merit.2, separated⟩

/-- ST Suppl. 70.2. Attribution through a principle (reply 2). -/
theorem an_act_ascribed_to_the_soul_as_principle_can_still_have_the_composite_as_its_actual_subject
    (E : Type)
    (fear : E)
    (ascribedToSoul requiresComposite : E → Prop)
    (reading : ascribedToSoul fear ∧ requiresComposite fear)
    : ¬ (∀ a, ascribedToSoul a → ¬ requiresComposite a) := fun h => h fear reading.1 reading.2

/-- ST Suppl. 70.2. An open question and an intellectual likeness (reply 3). -/
theorem a_sleeping_persons_use_of_an_organ_prevents_direct_transfer_of_imaginative_vision_to_a_separated_soul
    (E : Type)
    (sleeper separated : E)
    (represents requiresOrganOfImagination : E → Prop)
    (sleeping : represents sleeper ∧ requiresOrganOfImagination sleeper)
    (separate : represents separated ∧ ¬ requiresOrganOfImagination separated)
    : ¬ (∀ x, represents x → requiresOrganOfImagination x) ∧ sleeper ≠ separated := ⟨fun h => separate.2 (h separated separate.1), fun e => separate.2 (e ▸ sleeping.2)⟩

/-- ST Suppl. 70.2. Two senses of memory (reply 4). -/
theorem an_intellectual_memory_extending_to_present_things_cannot_be_identified_with_sensory_memory_of_the_past_as_past
    (E : Type)
    (present : E)
    (intellectuallyRetained pastAsPast : E → Prop)
    (augustinianRange : intellectuallyRetained present ∧ ¬ pastAsPast present)
    : ¬ (∀ x, intellectuallyRetained x → pastAsPast x) := fun h => augustinianRange.2 (h present augustinianRange.1)

/-- ST Suppl. 70.2. Passion and act of will (reply 5). -/
theorem an_act_of_will_can_ground_joy_without_the_motion_of_the_heart_required_for_a_sensory_passion
    (E : Type)
    (act : E)
    (willingJoy movedHeart sensoryPassion : E → Prop)
    (intellectual : willingJoy act ∧ ¬ movedHeart act)
    (organic : ∀ a, sensoryPassion a → movedHeart a)
    : willingJoy act ∧ ¬ sensoryPassion act := ⟨intellectual.1, fun h => intellectual.2 (organic act h)⟩

/-- ST Suppl. 70.3. Augustine on likenesses of bodies (objection 1). -/
theorem restricting_the_immediate_object_of_sorrow_to_an_apprehended_likeness_does_not_exclude_an_external_remote_cause
    (E : Type)
    (image fire : E)
    (immediate remote : E → Prop)
    (reading : immediate image ∧ remote fire)
    (distinction : ¬ immediate fire)
    : remote fire ∧ image ≠ fire := ⟨reading.2, fun h => distinction (h ▸ reading.1)⟩

/-- ST Suppl. 70.3. The agent and the patient in Augustine (objection 2). -/
theorem the_nobility_objection_excludes_action_only_under_the_comparison_that_supplies_the_relevant_causal_power
    (fireRank soulRank : Nat)
    (naturalComparison : fireRank < soulRank)
    : ¬ soulRank ≤ fireRank := Nat.not_le_of_gt naturalComparison

/-- ST Suppl. 70.3. Common matter and transmutation (objection 3). -/
theorem absence_of_common_matter_excludes_transmutation_under_the_material_communication_principle
    (E : Type)
    (fire soul : E)
    (sharesMatter transmutesIntoOwnNature : E → E → Prop)
    (aristotleAndBoethius : ∀ a p, transmutesIntoOwnNature a p → sharesMatter a p)
    (difference : ¬ sharesMatter fire soul)
    : ¬ transmutesIntoOwnNature fire soul := fun h => difference (aristotleAndBoethius fire soul h)

/-- ST Suppl. 70.3. Knowledge as a perfection (objection 4). -/
theorem a_form_received_spiritually_can_perfect_the_knower_without_accounting_for_the_restraint_alleged_as_penal
    (E : Type)
    (object : E)
    (knownAsForm perfectsKnower imposesRestraint : E → Prop)
    (reception : knownAsForm object)
    (perfection : ∀ x, knownAsForm x → perfectsKnower x)
    (distinction : ¬ imposesRestraint object)
    : perfectsKnower object ∧ ¬ imposesRestraint object := ⟨perfection object reception, distinction⟩

/-- ST Suppl. 70.3. Gregory on seeing the fire (objection 5). -/
theorem the_pleasure_of_contemplation_does_not_by_itself_exclude_sorrow_about_an_apprehended_harm
    (E : Type)
    (object : E)
    (intellectuallyKnown harmful : E → Prop)
    (caseGiven : intellectuallyKnown object ∧ harmful object)
    : ¬ (∀ x, intellectuallyKnown x → ¬ harmful x) := fun h => h object caseGiven.1 caseGiven.2

/-- ST Suppl. 70.3. The mode of union (objection 6). -/
theorem the_analogy_with_bodily_union_cannot_establish_that_the_soul_is_the_substantial_form_of_fire
    (E : Type)
    (soul body fire : E)
    (informs retainedBy : E → E → Prop)
    (bodyUnion : informs soul body)
    (fireCase : retainedBy soul fire ∧ ¬ informs soul fire)
    : ¬ (∀ s x, retainedBy s x → informs s x) ∧ body ≠ fire := ⟨fun h => fireCase.2 (h soul fire fireCase.1), fun e => fireCase.2 (e ▸ bodyUnion)⟩

/-- ST Suppl. 70.3. Physical contact and common boundaries (objection 7). -/
theorem the_absence_of_joint_bodily_boundaries_excludes_physical_contact_if_physical_contact_requires_them
    (E : Type)
    (fire soul : E)
    (contact commonBoundaries : E → E → Prop)
    (physical : ∀ a p, contact a p → commonBoundaries a p)
    (incorporeal : ¬ commonBoundaries fire soul)
    : ¬ contact fire soul := fun h => incorporeal (physical fire soul h)

/-- ST Suppl. 70.3. A separated spirit outside the assigned place (objection 8). -/
theorem the_absence_of_an_affected_medium_rules_out_immediate_action_at_distance_under_the_rule_for_an_organic_agent
    (E : Type)
    (exterior medium : E)
    (directlyAffected affectedIntermediary : E → Prop)
    (propagation : directlyAffected exterior → affectedIntermediary medium)
    (experience : ¬ affectedIntermediary medium)
    : ¬ directlyAffected exterior := fun h => experience (propagation h)

/-- ST Suppl. 70.3. Matthew 25:41 and the shared condition (contrary argument 1). -/
theorem matthews_fire_and_the_shared_incorporeal_condition_support_the_inference_from_demons_to_separated_souls_given_the_transfer_rule
    (E : Type)
    (demon soul fire : E)
    (suffersFrom : E → E → Prop)
    (incorporeal : E → Prop)
    (scripture : suffersFrom demon fire)
    (alike : incorporeal demon ∧ incorporeal soul)
    (comparison : ∀ d s, incorporeal d → incorporeal s → suffersFrom d fire → suffersFrom s fire)
    : suffersFrom soul fire := comparison demon soul alike.1 alike.2 scripture

/-- ST Suppl. 70.3. Penalty and the prior object of choice (contrary argument 2). -/
theorem the_correspondence_between_fault_and_penalty_supports_the_proposed_penal_order_under_a_stated_principle_of_measure
    (E : Type)
    (soul : E)
    (freelySubjectedToCorporeal fittingRestraint : E → Prop)
    (fault : freelySubjectedToCorporeal soul)
    (proportionality : ∀ s, freelySubjectedToCorporeal s → fittingRestraint s)
    : fittingRestraint soul := proportionality soul fault

/-- ST Suppl. 70.3. The greater union of form and matter (contrary argument 3). -/
theorem an_actual_union_of_spiritual_form_and_bodily_matter_defeats_a_blanket_prohibition_on_all_spiritual_bodily_relations
    (E : Type)
    (soul body : E)
    (spiritual corporeal : E → Prop)
    (related : E → E → Prop)
    (formMatter : spiritual soul ∧ corporeal body ∧ related soul body)
    : ¬ (∀ s b, spiritual s → corporeal b → ¬ related s b) := fun h => h soul body formMatter.1 formMatter.2.1 formMatter.2.2

/-- ST Suppl. 70.3. A corporeal thing acting as an instrument (co.). -/
theorem the_sources_instrumental_account_requires_local_relation_imposed_detention_real_impediment_and_apprehension
    (E : Type)
    (soul fire : E)
    (located detained impeded apprehends grieves : E → E → Prop)
    (instrumental : E → Prop)
    (naturalRelation : located soul fire)
    (principalAgent : instrumental fire)
    (detention : ∀ s f, located s f → instrumental f → detained s f)
    (restraint : ∀ s f, detained s f → impeded s f)
    (cognition : apprehends soul fire)
    (grief : ∀ s f, impeded s f → apprehends s f → grieves s f)
    : detained soul fire ∧ impeded soul fire ∧ grieves soul fire := by
  have held := detention soul fire naturalRelation principalAgent
  have harmed := restraint soul fire held
  exact ⟨held, harmed, grief soul fire harmed cognition⟩

/-- ST Suppl. 70.3. Two readings of Augustine (reply 1). -/
theorem a_remote_exterior_cause_can_operate_through_an_inner_apprehension_that_is_the_proximate_cause_of_grief
    (E : Type)
    (fire apprehension grief : E)
    (remoteGround immediateGround : E → E → Prop)
    (links : remoteGround fire apprehension ∧ immediateGround apprehension grief)
    : ∃ intermediate, remoteGround fire intermediate ∧ immediateGround intermediate grief := ⟨apprehension, links⟩

/-- ST Suppl. 70.3. Two comparisons of causal rank (reply 2). -/
theorem an_ordering_by_natural_rank_need_not_agree_with_an_ordering_by_instrumental_authority
    (naturalFire naturalSoul asInstrument actingOverSoul : Nat)
    (natural : naturalFire < naturalSoul)
    (instrumental : actingOverSoul < asInstrument)
    : naturalFire < naturalSoul ∧ ¬ asInstrument ≤ actingOverSoul := ⟨natural, Nat.not_le_of_gt instrumental⟩

/-- ST Suppl. 70.3. The range of the rule in Aristotle and Boethius (reply 3). -/
theorem the_material_transmutation_rule_does_not_extend_to_every_case_of_detention
    (E : Type)
    (fire soul : E)
    (detains transmutes : E → E → Prop)
    (mode : detains fire soul ∧ ¬ transmutes fire soul)
    : ¬ (∀ a p, detains a p → transmutes a p) := fun h => mode.2 (h fire soul mode.1)

/-- ST Suppl. 70.3. Detention in reply to the reception argument (reply 4). -/
theorem restraint_can_be_predicated_without_postulating_an_influx_of_a_form_into_the_restrained_subject
    (E : Type)
    (fire soul : E)
    (restrains communicatesForm : E → E → Prop)
    (distinction : restrains fire soul ∧ ¬ communicatesForm fire soul)
    : ¬ (∀ a p, restrains a p → communicatesForm a p) := fun h => distinction.2 (h fire soul distinction.1)

/-- ST Suppl. 70.3. Knowing an object as harmful (reply 5). -/
theorem recognition_of_a_real_harm_can_be_grievous_without_making_the_intelligible_form_a_harm_to_the_intellect_as_such
    (E : Type)
    (object : E)
    (perceivedAsHarm grieves harmsIntellectAsKnown : E → Prop)
    (known : perceivedAsHarm object)
    (response : ∀ x, perceivedAsHarm x → grieves x)
    (noIntellectualInjury : ¬ harmsIntellectAsKnown object)
    : grieves object ∧ ¬ harmsIntellectAsKnown object := ⟨response object known, noIntellectualInjury⟩

/-- ST Suppl. 70.3. Spiritual contact in the medieval cosmology (reply 7). -/
theorem the_mover_example_supplies_a_sense_of_contact_that_does_not_require_the_meeting_of_bodily_extremities
    (E : Type)
    (mover heaven : E)
    (virtualContact surfacesMeet : E → E → Prop)
    (analogy : virtualContact mover heaven ∧ ¬ surfacesMeet mover heaven)
    : ¬ (∀ a b, virtualContact a b → surfacesMeet a b) := fun h => analogy.2 (h mover heaven analogy.1)

/-- ST Suppl. 70.3. The example of a prisoner outside the prison (reply 8). -/
theorem a_prisoner_temporarily_outside_can_still_know_the_sentencing_relation_and_be_distressed_by_it
    (E : Type)
    (prisoner prison : E)
    (outside knowsSentence grieves : E → E → Prop)
    (outsideNow : outside prisoner prison)
    (stillSentenced : knowsSentence prisoner prison)
    (awareness : ∀ p j, knowsSentence p j → grieves p j)
    : outside prisoner prison ∧ grieves prisoner prison := ⟨outsideNow, awareness prisoner prison stillSentenced⟩

end Aquinas.Supplement
