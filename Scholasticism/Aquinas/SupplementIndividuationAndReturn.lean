import Scholasticism.Aquinas.SupplementDissolutionAndIdentity

namespace Aquinas.Supplement

/-- ST Suppl. 79.1. The unadorned grain in 1 Corinthians 15:37 (objection 1). -/
theorem loss_of_numerical_identity_in_a_seed_analogy_transfers_only_if_the_analogy_preserves_that_feature
    (E : Type)
    (seedBefore seedAfter bodyBefore bodyAfter : E)
    (analogue : E → E)
    (token : E → Nat)
    (contrast : token seedBefore ≠ token seedAfter)
    (bridge : (token seedBefore ≠ token seedAfter) → token (analogue seedBefore) ≠ token (analogue seedAfter))
    (counterparts : analogue seedBefore = bodyBefore ∧ analogue seedAfter = bodyAfter)
    : token bodyBefore ≠ token bodyAfter := by
  have h := bridge contrast
  simpa only [counterparts.1,counterparts.2] using h

/-- ST Suppl. 79.1. A fitting instrument for a changed agent (objection 2). -/
theorem difference_in_condition_implies_a_different_bodily_subject_only_under_a_one_body_per_condition_assumption
    (E : Type)
    (first later : E)
    (soulCondition bodyId : E → Nat)
    (conditionChanges : soulCondition first ≠ soulCondition later)
    (injectCondition : ∀ x y, bodyId x = bodyId y → soulCondition x = soulCondition y)
    : bodyId first ≠ bodyId later := fun h => conditionChanges (injectCondition first later h)

/-- ST Suppl. 79.1. A duplicated negation in the electronic objection (objection 3). -/
theorem indistinguishability_of_two_portions_under_a_restricted_criterion_cannot_establish_identity_of_the_body_made_from_one_when_the_other_would_fail
    (E : Type)
    (old other : E)
    (adequateSource : E → Prop)
    (primeMatterOnly : adequateSource old ↔ adequateSource other)
    (substituteFails : ¬ adequateSource other)
    : ¬ adequateSource old := fun h => substituteFails (primeMatterOnly.mp h)

/-- ST Suppl. 79.1. Whether the form of the mixture is substantial (objection 4). -/
theorem the_loss_of_an_essential_form_would_destroy_numerical_identity_if_the_form_of_mixture_were_essential_in_the_relevant_sense
    (E : Type)
    (earlier later : E)
    (bodyId mixtureForm : E → Nat)
    (interruption : mixtureForm earlier ≠ mixtureForm later)
    (essential : ∀ x y, bodyId x = bodyId y → mixtureForm x = mixtureForm y)
    : bodyId earlier ≠ bodyId later := fun h => interruption (essential earlier later h)

/-- ST Suppl. 79.1. In my flesh in Job 19:26 (contrary argument 1). -/
theorem the_first_person_possessive_identifies_the_restored_flesh_with_the_speakers_own_under_the_reading_of_job
    (E : Type)
    (speaker restored : E)
    (fleshOf : E → E)
    (seesIn : E → E → Prop)
    (promise : seesIn speaker restored)
    (myFlesh : restored = fleshOf speaker)
    : seesIn speaker (fleshOf speaker) := myFlesh ▸ promise

/-- ST Suppl. 79.1. The definition credited to Damascene (contrary argument 2). -/
theorem a_second_rising_of_the_very_thing_that_fell_excludes_a_distinct_substitute
    (E : Type)
    (fallen substitute : E)
    (properRising : E → Prop)
    (definitionOfRising : ∀ x, properRising x → x = fallen)
    (different : substitute ≠ fallen)
    : ¬ properRising substitute := fun h => different (definitionOfRising substitute h)

/-- ST Suppl. 79.1. Numerical return, recurrence in the species and transmigration (co.). -/
theorem the_same_subject_condition_in_the_definition_of_resurrection_excludes_another_human_or_a_body_of_another_kind
    (E : Type)
    (former similar alien : E)
    (kind : E → Nat)
    (properlyRestores : E → Prop)
    (sameSubject : ∀ b, properlyRestores b → b = former)
    (merelySimilar : similar ≠ former ∧ kind similar = kind former)
    (differentKind : kind alien ≠ kind former)
    : (¬ properlyRestores similar ∧ kind similar = kind former) ∧ ¬ properlyRestores alien := ⟨⟨fun h => merelySimilar.1 (sameSubject similar h),merelySimilar.2⟩,fun h => differentKind (congrArg kind (sameSubject alien h))⟩

/-- ST Suppl. 79.1. Transferring one feature of the seed analogy (reply 1). -/
theorem the_same_subject_may_have_an_old_and_a_new_condition_while_an_analogue_changes_both_subject_and_condition
    (E : Type)
    (old new : E)
    (bodyId condition : E → Nat)
    (identity : bodyId old = bodyId new)
    (novelty : condition old ≠ condition new)
    : (bodyId old = bodyId new) ∧ ¬ (∀ x y, bodyId x = bodyId y → condition x = condition y) := ⟨identity,fun h => novelty (h old new identity)⟩

/-- ST Suppl. 79.1. Glory or misery as a change of condition (reply 2). -/
theorem a_difference_of_glory_or_misery_does_not_distinguish_substantial_natures_when_the_condition_is_accidental
    (E : Type)
    (before after : E)
    (nature glory : E → Nat)
    (naturePersists : nature before = nature after)
    (accidentChanges : glory before ≠ glory after)
    : ¬ (∀ x y, glory x ≠ glory y → nature x ≠ nature y) := fun h => h before after accidentChanges naturePersists

/-- ST Suppl. 79.1. Averroes and indeterminate dimensions (reply 3). -/
theorem different_portions_of_matter_can_share_a_form_while_retaining_a_distinct_criterion_of_material_continuity
    (E : Type)
    (former current unrelated : E)
    (portion formOf : E → Nat)
    (materialContinuity : portion current = portion former)
    (alien : portion unrelated ≠ portion former)
    (outward : formOf unrelated = formOf current)
    : portion current ≠ portion unrelated ∧ formOf unrelated = formOf current := ⟨fun h => alien (h.symm.trans materialContinuity),outward⟩

/-- ST Suppl. 79.1. The form of mixture, a disposition and the rational soul (reply 4). -/
theorem a_supposed_prior_substantial_form_is_excluded_if_it_would_make_the_rational_souls_union_accidental
    (priorSubstantial accidentalUnion mixtureDisappears : Prop)
    (consequence : priorSubstantial → accidentalUnion)
    (hylomorphism : ¬ accidentalUnion)
    (bodilyChange : mixtureDisappears)
    : ¬ priorSubstantial ∧ mixtureDisappears := ⟨fun h => hylomorphism (consequence h),bodilyChange⟩

/-- ST Suppl. 79.2. Aristotle on the cycle of generation (objection 1). -/
theorem a_rule_restricted_to_natural_generation_covers_the_restored_person_only_if_restoration_is_also_natural_generation
    (E : Type)
    (event : E)
    (generated replacement : E → Prop)
    (aristotle : ∀ x, generated x → replacement x)
    (assimilation : generated event)
    : replacement event := aristotle event assimilation

/-- ST Suppl. 79.2. The humanity of Socrates and Plato and the act of union (objection 2). -/
theorem the_repetition_of_an_act_of_union_would_make_a_different_person_only_if_the_identity_of_the_act_were_essential_to_the_person
    (E : Type)
    (first second : E)
    (personId unionAct : E → Nat)
    (newUnion : unionAct first ≠ unionAct second)
    (essentialAct : ∀ x y, personId x = personId y → unionAct x = unionAct y)
    : personId first ≠ personId second := fun h => newUnion (essentialAct first second h)

/-- ST Suppl. 79.2. Whether the animal is defined by substance or by a power (objection 3). -/
theorem loss_of_identical_sensory_powers_would_exclude_personal_identity_only_through_two_additional_identity_conditions
    (E : Type)
    (first second : E)
    (person animal power : E → Nat)
    (lost : power first ≠ power second)
    (persons : ∀ x y, person x = person y → animal x = animal y)
    (sensory : ∀ x y, animal x = animal y → power x = power y)
    : person first ≠ person second := fun h => lost (sensory first second (persons first second h))

/-- ST Suppl. 79.2. The rebuilt statue (objection 4). -/
theorem an_artefact_rebuilt_from_the_same_bronze_can_supply_a_counterexample_to_identifying_artistic_form_with_matter
    (E : Type)
    (old new : E)
    (bronze artisticForm : E → Nat)
    (material : bronze old = bronze new)
    (shapeToken : artisticForm old ≠ artisticForm new)
    : ¬ (∀ x y, bronze x = bronze y → artisticForm x = artisticForm y) := fun h => shapeToken (h old new material)

/-- ST Suppl. 79.2. I myself in Job 19:27 (contrary argument 1). -/
theorem jobs_self_reference_excludes_another_person_as_the_subject_of_the_speakers_future_vision
    (E : Type)
    (speaker witness : E)
    (futureSeer : E → Prop)
    (job : futureSeer speaker)
    (otherPerson : witness ≠ speaker)
    (selfReference : ∀ x, futureSeer x → x = speaker)
    : futureSeer speaker ∧ ¬ futureSeer witness := ⟨job,fun h => otherPerson (selfReference witness h)⟩

/-- ST Suppl. 79.2. Augustine on living again (contrary argument 2). -/
theorem return_to_life_by_someone_else_would_leave_the_deceased_person_outside_the_grammatical_subject_of_reviving
    (E : Type)
    (dead replacement : E)
    (revives : E → E → Prop)
    (augustine : ∀ x y, revives x y → x = y)
    (different : dead ≠ replacement)
    : ¬ revives dead replacement := fun h => different (augustine dead replacement h)

/-- ST Suppl. 79.2. The one for whom an end is intended (co.). -/
theorem identity_of_both_constituents_gives_the_identical_composite_in_the_hylomorphic_representation
    (E : Type)
    (first later : E)
    (soul body : E → Nat)
    (sameSoul : soul first = soul later)
    (sameBody : body first = body later)
    : (soul first, body first) = (soul later, body later) := by rw [sameSoul,sameBody]

/-- ST Suppl. 79.2. Natural recurrence and an enduring rational form (reply 1). -/
theorem a_cycle_that_produces_another_individual_of_a_species_does_not_exclude_a_restoration_that_preserves_the_subsistent_form
    (E : Type)
    (parent offspring restored : E)
    (species formId : E → Nat)
    (generation : species parent = species offspring ∧ formId parent ≠ formId offspring)
    (persistence : formId restored = formId parent)
    : formId restored ≠ formId offspring ∧ species parent = species offspring := ⟨fun h => generation.2 (persistence.symm.trans h),generation.1⟩

/-- ST Suppl. 79.2. Two accounts of the form of the whole (reply 2). -/
theorem distinct_acts_can_unite_numerically_identical_constituents_without_introducing_a_third_constitutive_form
    (E : Type)
    (generation resurrection : E)
    (soul body actId : E → Nat)
    (sameSoul : soul generation = soul resurrection)
    (sameBody : body generation = body resurrection)
    (distinctAct : actId generation ≠ actId resurrection)
    : (soul generation, body generation) = (soul resurrection, body resurrection) ∧ generation ≠ resurrection := ⟨identity_of_both_constituents_gives_the_identical_composite_in_the_hylomorphic_representation E generation resurrection soul body sameSoul sameBody,fun h => distinctAct (congrArg actId h)⟩

/-- ST Suppl. 79.2. Sensitive substance and organs as principles of action (reply 3). -/
theorem the_same_sensory_and_rational_soul_can_persist_without_the_same_individual_sensory_power
    (E : Type)
    (before after : E)
    (substantialSoul sensoryPower : E → Nat)
    (substance : substantialSoul before = substantialSoul after)
    (faculty : sensoryPower before ≠ sensoryPower after)
    : ¬ (∀ x y, substantialSoul x = substantialSoul y → sensoryPower x = sensoryPower y) := fun h => faculty (h before after substance)

/-- ST Suppl. 79.2. Statue as bronze and statue as artefact (reply 4). -/
theorem the_same_material_and_different_artistic_form_allow_opposite_identity_verdicts_under_different_respects
    (E : Type)
    (former rebuilt : E)
    (material artwork : E → Nat)
    (bronze : material former = material rebuilt)
    (changedForm : artwork former ≠ artwork rebuilt)
    : ¬ ((material former = material rebuilt) ↔ (artwork former = artwork rebuilt)) := fun h => changedForm (h.mp bronze)

end Aquinas.Supplement
