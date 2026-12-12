import Scholasticism.Aquinas.SupplementPresenceAndRest

namespace Aquinas.Supplement

/-- ST Suppl. 69.5. The metaphor of a bite (objection 1). -/
theorem delivering_some_within_a_region_while_others_remain_distinguishes_partial_release_from_deliverance_of_the_whole
    (E : Type)
    (father other : E)
    (inRegion released : E → Prop)
    (one : inRegion father ∧ released father)
    (another : inRegion other ∧ ¬ released other)
    : (∃ x, inRegion x ∧ released x) ∧ ¬ (∀ x, inRegion x → released x) := ⟨⟨father, one⟩, fun h => another.2 (h other another.1)⟩

/-- ST Suppl. 69.5. The descent in the Creed (objection 2). -/
theorem naming_the_place_of_descent_in_the_creed_can_support_a_common_regional_term_without_identifying_every_occupants_condition
    (E : Type)
    (fathers : E)
    (calledInferi siteOfFathers : E → Prop)
    (creedReading : calledInferi fathers ∧ siteOfFathers fathers)
    : ∃ r, calledInferi r ∧ siteOfFathers r := ⟨fathers, creedReading⟩

/-- ST Suppl. 69.5. Job 17:16 and the reference class of deepest (objection 3). -/
theorem the_identification_of_jobs_destination_with_the_deepest_place_requires_an_unqualified_reading_of_his_words
    (E : Type)
    (job : E)
    (goesToFathers goesToDeepest : E → Prop)
    (justMan : goesToFathers job)
    (literalClaim : goesToDeepest job)
    : ∃ s, goesToFathers s ∧ goesToDeepest s := ⟨job, justMan, literalClaim⟩

/-- ST Suppl. 69.5. Redemption as a distinguishing property (contrary argument 1). -/
theorem a_condition_from_which_release_occurs_differs_from_one_that_excludes_every_release
    (E : Type)
    (fathers condemned : E)
    (admitsRelease : E → Prop)
    (descent : admitsRelease fathers)
    (irrevocable : ¬ admitsRelease condemned)
    : fathers ≠ condemned := fun h => irrevocable (h ▸ descent)

/-- ST Suppl. 69.5. Augustine on Lazarus’s repose (contrary argument 2). -/
theorem the_rest_ascribed_to_lazarus_is_a_counterexample_to_a_universal_denial_of_rest_in_the_fathers_condition
    (E : Type)
    (lazarus : E)
    (amongFathers rests : E → Prop)
    (augustine : amongFathers lazarus ∧ rests lazarus)
    : ¬ (∀ x, amongFathers x → ¬ rests x) := fun h => h lazarus augustine.1 augustine.2

/-- ST Suppl. 69.5. Certain distinction of condition and a conjectural ordering of sites (co.). -/
theorem sensible_penalty_and_permanence_distinguish_two_conditions_even_if_one_places_their_sites_in_a_common_region
    (E : Type)
    (fathers condemned region : E)
    (locatedIn : E → E → Prop)
    (sensiblePenalty permanent : E → Prop)
    (hypothesisOfSituation : locatedIn fathers region ∧ locatedIn condemned region)
    (conditions : (¬ sensiblePenalty fathers ∧ ¬ permanent fathers) ∧ (sensiblePenalty condemned ∧ permanent condemned))
    : locatedIn fathers region ∧ locatedIn condemned region ∧ fathers ≠ condemned := ⟨hypothesisOfSituation.1, hypothesisOfSituation.2, fun h => conditions.1.1 (h ▸ conditions.2.1)⟩

/-- ST Suppl. 69.5. One regional name in the descent and the metaphor (reply 1). -/
theorem a_regional_name_for_the_creedal_descent_can_apply_to_the_part_freed_without_asserting_the_release_of_all
    (E : Type)
    (freed remnant region : E)
    (within : E → E → Prop)
    (delivered : E → Prop)
    (part : within freed region ∧ delivered freed)
    (rest : within remnant region ∧ ¬ delivered remnant)
    : (∃ x, within x region ∧ delivered x) ∧ (∃ x, within x region ∧ ¬ delivered x) := ⟨⟨freed, part⟩, ⟨remnant, rest⟩⟩

/-- ST Suppl. 69.5. Two possible readings of Job (reply 3). -/
theorem being_deeper_than_an_exterior_site_is_compatible_with_not_being_the_deepest_among_penal_sites
    (exterior fathers lower : Nat)
    (relativeDepth : exterior < fathers)
    (stillDeeper : fathers < lower)
    : exterior < fathers ∧ ¬ lower ≤ fathers := ⟨relativeDepth, Nat.not_le_of_gt stillDeeper⟩

/-- ST Suppl. 69.6. The appeal to a common original fault (objection 1). -/
theorem the_same_general_name_for_an_impediment_fixes_the_destination_only_if_every_relevant_aspect_is_shared
    (E : Type)
    (fathers children : E)
    (impedimentName condition : E → Nat)
    (common : impedimentName fathers = impedimentName children)
    (different : condition fathers ≠ condition children)
    : ¬ (∀ x y, impedimentName x = impedimentName y → condition x = condition y) := fun h => different (h fathers children common)

/-- ST Suppl. 69.6. Augustine’s expression mildest penalty (objection 2). -/
theorem a_minimum_relative_to_one_class_of_penalties_does_not_bound_all_penalties_outside_that_class
    (personalMinimum fathersDelay : Nat)
    (comparison : fathersDelay < personalMinimum)
    : ¬ personalMinimum ≤ fathersDelay := Nat.not_le_of_gt comparison

/-- ST Suppl. 69.6. An analogy based on duration (contrary argument 1). -/
theorem the_temporal_and_final_cases_are_distinguished_by_duration_in_both_halves_of_the_contrarys_analogy
    (E : Type)
    (purgatory hell fathers children : E)
    (temporary : E → Prop)
    (personal : temporary purgatory ∧ ¬ temporary hell)
    (original : temporary fathers ∧ ¬ temporary children)
    : purgatory ≠ hell ∧ fathers ≠ children := ⟨fun h => personal.2 (h ▸ personal.1), fun h => original.2 (h ▸ original.1)⟩

/-- ST Suppl. 69.6. Hope and the quality of a state (co.). -/
theorem hope_for_final_vision_distinguishes_the_fathers_condition_even_under_a_shared_geographical_hypothesis
    (E : Type)
    (fathers children region : E)
    (hopesForVision illuminatedByGrace : E → Prop)
    (associatedWith : E → E → Prop)
    (fathersState : hopesForVision fathers ∧ illuminatedByGrace fathers)
    (childrenState : ¬ hopesForVision children)
    (spatialHypothesis : associatedWith fathers region ∧ associatedWith children region)
    : fathers ≠ children ∧ (associatedWith fathers region ∧ associatedWith children region) := ⟨fun h => childrenState (h ▸ fathersState.1), spatialHypothesis⟩

/-- ST Suppl. 69.6. Two respects of the impediment (reply 1). -/
theorem an_impediment_ascribed_to_common_nature_can_remain_when_a_personal_impediment_has_been_removed
    (E : Type)
    (fathers children : E)
    (impededInNature impededPersonally : E → Prop)
    (fathersState : impededInNature fathers ∧ ¬ impededPersonally fathers)
    (childrenState : impededInNature children ∧ impededPersonally children)
    : (∃ x, impededInNature x ∧ ¬ impededPersonally x) ∧ (∃ x, impededInNature x ∧ impededPersonally x) := ⟨⟨fathers, fathersState⟩, ⟨children, childrenState⟩⟩

/-- ST Suppl. 69.6. A minimum over a restricted class (reply 2). -/
theorem a_delay_arising_from_nature_alone_falls_outside_the_class_used_to_state_augustines_minimum
    (E : Type)
    (fathers : E)
    (delayed personallyPenalized : E → Prop)
    (scope : delayed fathers ∧ ¬ personallyPenalized fathers)
    : ¬ (∀ x, delayed x → personallyPenalized x) := fun h => scope.2 (h fathers scope.1)

end Aquinas.Supplement
