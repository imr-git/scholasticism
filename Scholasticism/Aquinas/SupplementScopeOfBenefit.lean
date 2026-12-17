import Scholasticism.Aquinas.SupplementGeometryOfRemission

namespace Aquinas.Supplement

/-- ST Suppl. 71.7. An impediment originating with another (objection 1). -/
theorem the_possibility_of_help_from_another_in_original_sin_does_not_decide_the_time_in_which_the_source_allows_that_help
    (E : Type)
    (early afterDeath : E)
    (openToFirstGrace : E → Prop)
    (temporal : openToFirstGrace early ∧ ¬ openToFirstGrace afterDeath)
    : early ≠ afterDeath := fun h => temporal.2 (h ▸ temporal.1)

/-- ST Suppl. 71.7. The domain of the Augustinian classification (objection 2). -/
theorem being_outside_the_extreme_category_of_evil_is_insufficient_if_the_quoted_class_is_further_restricted_to_the_baptized
    (E : Type)
    (child : E)
    (extreme baptized : E → Prop)
    (sourceCase : ¬ extreme child ∧ ¬ baptized child)
    : ¬ (∀ x, ¬ extreme x → (¬ extreme x ∧ baptized x)) := fun h => sourceCase.2 (h child sourceCase.1).2

/-- ST Suppl. 71.7. The contrary’s condition from Lombard (contrary argument 1). -/
theorem the_absence_of_the_stated_requisite_excludes_a_benefit_under_the_augustinian_rule_cited_in_the_contrary
    (E : Type)
    (child : E)
    (departedWithFaithAndCharity canBenefit : E → Prop)
    (rule : ∀ p, canBenefit p → departedWithFaithAndCharity p)
    (medievalPremise : ¬ departedWithFaithAndCharity child)
    : ¬ canBenefit child := fun h => medievalPremise (rule child h)

theorem the_earlier_departed_case_excludes_the_proposed_help_if_it_would_require_an_acquisition_of_essential_status
    (route : RouteOfSuffrage) (help : Prop)
    (requiresFirstGrace : help → availableFromAnother route .essentialStatus .departed = true) :
    ¬ help := by
  intro h
  have unavailable :=
    (the_departed_case_in_the_previous_classification_allows_incidental_help_and_closes_both_routes_to_a_new_essential_status route).2
  rw [unavailable] at requiresFirstGrace
  cases requiresFirstGrace h

/-- ST Suppl. 71.7. Separating the impediment from the time of a remedy (reply 1). -/
theorem the_response_to_an_inherited_impediment_during_life_does_not_establish_postmortem_acquisition_of_first_grace
    (E : Type)
    (life afterDeath : E)
    (helpAgainstOriginal possibleFirstGrace : E → Prop)
    (earlier : helpAgainstOriginal life)
    (later : ¬ possibleFirstGrace afterDeath)
    (requirement : helpAgainstOriginal afterDeath → possibleFirstGrace afterDeath)
    : helpAgainstOriginal life ∧ ¬ helpAgainstOriginal afterDeath := ⟨earlier, fun h => later (requirement h)⟩

/-- ST Suppl. 71.7. The omitted qualifier in the quotation (reply 2). -/
theorem a_sentence_quantifying_over_all_baptized_persons_has_no_instance_at_an_unbaptized_person_without_an_additional_rule
    (E : Type)
    (child : E)
    (baptized intermediate : E → Prop)
    (outside : ¬ baptized child)
    (namedClass : intermediate child)
    : intermediate child ∧ ¬ (baptized child ∧ intermediate child) := ⟨namedClass, fun h => outside h.1⟩

/-- ST Suppl. 71.8. The collect at Mass (objection 1). -/
theorem language_about_the_glory_of_the_saints_does_not_fix_the_subject_in_whom_an_increase_occurs
    (E : Type)
    (saints worshippers : E)
    (increasesIn : E → Prop)
    (reading : increasesIn worshippers ∧ ¬ increasesIn saints)
    : worshippers ≠ saints := fun h => reading.2 (h ▸ reading.1)

/-- ST Suppl. 71.8. The fraction of the host (objection 2). -/
theorem sacramental_signification_cannot_entail_modification_of_every_thing_signified_if_christ_is_signified_without_being_modified
    (E : Type)
    (christ : E)
    (signified modifiedBySacrament : E → Prop)
    (christologicalCase : signified christ ∧ ¬ modifiedBySacrament christ)
    : ¬ (∀ x, signified x → modifiedBySacrament x) := fun h => christologicalCase.2 (h christ christologicalCase.1)

/-- ST Suppl. 71.8. Joy over one who repents in Luke 15:10 (objection 3). -/
theorem more_events_over_which_one_rejoices_need_not_imply_a_greater_intensity_of_joy
    (earlierCount laterCount earlierIntensity laterIntensity : Nat)
    (objectsIncrease : earlierCount < laterCount)
    (measureUnchanged : earlierIntensity = laterIntensity)
    : earlierCount < laterCount ∧ ¬ earlierIntensity < laterIntensity := by omega

/-- ST Suppl. 71.8. The sermon attributed to Damascene quoting Chrysostom (objection 4). -/
theorem an_attribution_of_added_reward_requires_identifying_whose_act_supplies_its_ground
    (E : Type)
    (donor deceased : E)
    (gainsFromOwnCharity : E → Prop)
    (donorsCase : gainsFromOwnCharity donor)
    (distinct : donor ≠ deceased)
    : ∃ p, p ≠ deceased ∧ gainsFromOwnCharity p := ⟨donor, distinct, donorsCase⟩

/-- ST Suppl. 71.8. Augustine on the martyr’s prayer (contrary argument 1). -/
theorem praying_through_a_martyrs_intercession_is_distinct_from_praying_to_supply_a_need_in_the_martyr
    (E : Type)
    (martyr : E)
    (intercedes isNeedyBeneficiary : E → Prop)
    (augustinianPractice : intercedes martyr ∧ ¬ isNeedyBeneficiary martyr)
    : ¬ (∀ s, intercedes s → isNeedyBeneficiary s) := fun h => augustinianPractice.2 (h martyr augustinianPractice.1)

/-- ST Suppl. 71.8. What it means to require assistance (contrary argument 2). -/
theorem remedial_help_requires_a_deficiency_and_hence_does_not_apply_to_the_blessed_under_the_sources_perfection_premise
    (E : Type)
    (saint : E)
    (lacksGood needsRemedy : E → Prop)
    (rule : ∀ s, needsRemedy s → lacksGood s)
    (complete : ¬ lacksGood saint)
    : ¬ needsRemedy saint := fun h => complete (rule saint h)

/-- ST Suppl. 71.8. Absence of need in the saints in glory (co.). -/
theorem if_suffrage_would_remedy_a_particular_deficiency_then_absence_of_every_such_deficiency_excludes_that_kind_of_help
    (E : Type)
    (saint : E)
    (assisted : E → Prop)
    (lacks : E → E → Prop)
    (remedialMeaning : ∀ s, assisted s → ∃ g, lacks s g)
    (perfection : ∀ g, ¬ lacks saint g)
    : ¬ assisted saint := fun h => (remedialMeaning saint h).elim (fun g missing => perfection g missing)

/-- ST Suppl. 71.8. Whose glory and whose benefit? (reply 1). -/
theorem public_celebration_of_glory_can_benefit_the_worshippers_while_leaving_its_objects_intrinsic_glory_unchanged
    (E : Type)
    (before after : E)
    (publicCelebration intrinsicGlory : E → Nat)
    (solemnity : publicCelebration before < publicCelebration after)
    (fixed : intrinsicGlory before = intrinsicGlory after)
    : publicCelebration before < publicCelebration after ∧ intrinsicGlory before = intrinsicGlory after := ⟨solemnity, fixed⟩

/-- ST Suppl. 71.8. The sign, the recipient and the source of efficacy (reply 2). -/
theorem the_recipient_can_be_changed_by_a_sacrament_that_signifies_another_person_without_changing_that_person
    (E : Type)
    (christ recipient : E)
    (signified receivesEffect : E → Prop)
    (sign : signified christ ∧ ¬ receivesEffect christ)
    (effect : receivesEffect recipient)
    : recipient ≠ christ ∧ signified christ := ⟨fun h => sign.2 (h ▸ effect), sign.1⟩

/-- ST Suppl. 71.8. Formal intensity and material extension (reply 3). -/
theorem an_additional_object_of_joy_can_expand_its_range_while_the_common_formal_ground_fixes_its_measure
    (E : Type)
    (before after newGood : E)
    (enjoyed : E → E → Prop)
    (formalGround : E → Nat)
    (intensity : Nat → Nat)
    (newObject : ¬ enjoyed before newGood ∧ enjoyed after newGood)
    (sameGround : formalGround before = formalGround after)
    : (¬ enjoyed before newGood ∧ enjoyed after newGood) ∧ intensity (formalGround before) = intensity (formalGround after) := ⟨newObject, congrArg intensity sameGround⟩

/-- ST Suppl. 71.8. Who is the beneficiary in the sermon? (reply 4). -/
theorem a_disposition_made_while_living_can_ground_a_later_attribution_of_reward_to_the_departed
    (orderInLife offeringLater : Nat)
    (wasOwnAct : Prop)
    (sequence : orderInLife < offeringLater)
    (attributable : wasOwnAct)
    : orderInLife ≠ offeringLater ∧ wasOwnAct := ⟨Nat.ne_of_lt sequence, attributable⟩

end Aquinas.Supplement
