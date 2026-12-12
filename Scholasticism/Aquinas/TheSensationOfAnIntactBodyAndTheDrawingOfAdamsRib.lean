import Scholasticism.Aquinas.AdamsConditionalPreservationAndTheHealthOfTheRisenBody

namespace Aquinas.Prima

/-- ST I. 97.2, arg. 1 Sensing as reception. -/
theorem an_act_of_sensation_establishes_receptivity_in_the_broad_sense_without_showing_any_injury_to_the_recipient
    (Event : Type)
    (seeing : Event)
    (senses receives harms : Event → Prop)
    (exercise : senses seeing ∧ ¬ harms seeing)
    (reception : ∀ e, senses e → receives e)
    : (receives seeing ∧ ¬ harms seeing) ∧ ¬ (∀ e, receives e → harms e) := by
  have r := reception _ exercise.1
  exact ⟨⟨r,exercise.2⟩,fun all => exercise.2 (all _ r)⟩

/-- ST I. 97.2, arg. 2 The sleep in Genesis. -/
theorem the_sleep_sent_to_adam_is_a_bodily_change_without_an_inference_from_sleep_to_bodily_defect
    (Event : Type)
    (deepSleep : Event)
    (sleep change departsFromOrder : Event → Prop)
    (genesis : sleep deepSleep)
    (bodily : ∀ e, sleep e → change e)
    (fitting : ∀ e, sleep e → ¬ departsFromOrder e)
    : (change deepSleep ∧ ¬ departsFromOrder deepSleep) ∧ ¬ (∀ e, change e → departsFromOrder e) := by
  have c := bodily _ genesis
  have n := fitting _ genesis
  exact ⟨⟨c,n⟩,fun all => n (all _ c)⟩

/-- ST I. 97.2, arg. 3 Removal of a part. -/
theorem a_rib_removed_in_forming_the_first_woman_is_a_counterexample_to_the_claim_that_every_removed_part_is_due_to_individual_integrity
    (Part : Type)
    (rib : Part)
    (retained essential generative : Part → Prop)
    (taken : ¬ retained rib)
    (origin : generative rib)
    (integrity : ∀ p, essential p → retained p)
    : (generative rib ∧ ¬ essential rib) ∧ ¬ (∀ p, ¬ retained p → essential p) := by
  have h := the_loss_of_something_needed_for_generation_can_leave_every_requirement_for_individual_integrity_satisfied Part rib retained essential generative taken origin integrity
  exact ⟨h.1,fun all => h.1.2 (all _ taken)⟩

/-- ST I. 97.2, arg. 4 The hard object and the soft body. -/
theorem the_possible_injury_to_a_soft_body_on_impact_does_not_entail_the_occurrence_of_an_unavoided_impact
    (Encounter : Type)
    (hazard : Encounter)
    (wouldInjure impacts hurts : Encounter → Prop)
    (hard : wouldInjure hazard)
    (avoided : ¬ impacts hazard)
    (condition : ∀ e, hurts e → impacts e)
    : (wouldInjure hazard ∧ ¬ hurts hazard) ∧ ¬ (∀ e, wouldInjure e → hurts e) := by
  have n := fun h => avoided (condition _ h)
  exact ⟨⟨hard,n⟩,fun h => n (h _ hard)⟩

/-- ST I. 97.2, s. c. The argument from intensified passion. -/
theorem an_intensifiable_destructive_change_is_excluded_only_given_a_degree_that_would_dissolve_the_subject
    (Course : Type)
    (injury : Course)
    (possible : Course → Prop)
    (destructive : Course → Prop)
    (reachesThreshold : Course → Prop)
    (intensity : possible injury → (∃ c, possible c ∧ reachesThreshold c))
    (lethal : ∀ c, reachesThreshold c → destructive c)
    (guarded : ∀ c, possible c → ¬ destructive c)
    : ¬ possible injury ∧ ¬ (∃ c, possible c ∧ reachesThreshold c) := by
  have no : ¬ (∃ c, possible c ∧ reachesThreshold c) := by
    rintro ⟨c,p,t⟩
    exact guarded _ p (lethal _ t)
  exact ⟨fun h => no (intensity h),no⟩

/-- ST I. 97.2, co. Two senses of passion. -/
theorem perfection_received_in_sensing_can_coexist_with_prevention_of_any_harm_in_the_state_of_innocence
    (State : Type)
    (original : State)
    (perceives changes harms safeguarded : State → Prop)
    (sense : perceives original)
    (reception : ∀ t, perceives t → changes t)
    (gift : safeguarded original)
    (defense : ∀ t, safeguarded t → ¬ harms t)
    : (changes original ∧ ¬ harms original) ∧ ¬ (∀ t, changes t → harms t) := by
  have h := life_can_receive_perfections_without_suffering_harm State original perceives changes harms safeguarded sense reception gift defense
  exact ⟨h,fun all => h.2 (all _ h.1)⟩

/-- ST I. 97.2, ad 1 Perception and sleep under one answer. -/
theorem the_single_reply_to_the_first_two_arguments_places_both_sensing_and_sleeping_among_changes_ordered_to_natural_good
    (Event : Type)
    (sight sleep : Event)
    (received beneficial displaced : Event → Prop)
    (acts : received sight ∧ received sleep)
    (goods : beneficial sight ∧ beneficial sleep)
    (order : ∀ e, beneficial e → ¬ displaced e)
    : (received sight ∧ ¬ displaced sight) ∧ (received sleep ∧ ¬ displaced sleep) ∧ ¬ (∀ e, received e → displaced e) := by
  have s := order _ goods.1
  exact ⟨⟨acts.1,s⟩,⟨acts.2,order _ goods.2⟩,fun all => s (all _ acts.1)⟩

/-- ST I. 97.2, ad 3 The comparison with generation. -/
theorem the_separation_of_seed_and_the_removal_of_the_rib_refer_to_generation_without_proving_an_injury_to_adams_individual_nature
    (Event : Type)
    (seed rib : Event)
    (separates painless possibleWithoutPain : Event → Prop)
    (ordinary : separates seed ∧ painless seed)
    (potential : ∀ e, painless e → possibleWithoutPain e)
    (analogy : possibleWithoutPain seed → possibleWithoutPain rib)
    : possibleWithoutPain rib ∧ ¬ (∀ e, separates e → ¬ painless e) := by
  have h := the_painless_example_of_a_generative_separation_blocks_the_claim_that_separation_as_such_always_hurts Event seed rib separates painless possibleWithoutPain ordinary potential analogy
  exact ⟨h.2,h.1⟩

/-- ST I. 97.2, ad 4 Two means of protection. -/
theorem reason_avoids_foreseen_dangers_and_providence_excludes_unforeseen_harm_under_two_distinct_premises
    (Encounter : Type)
    (threatens foreseen avoided harms : Encounter → Prop)
    (prudence : ∀ e, threatens e → foreseen e → avoided e)
    (avoidance : ∀ e, avoided e → ¬ harms e)
    (provision : ∀ e, threatens e → ¬ foreseen e → ¬ harms e)
    : ∀ e, threatens e → ¬ harms e := by
  intro e h
  by_cases p : foreseen e
  · exact avoidance _ (prudence _ h p)
  · exact provision _ h p

end Aquinas.Prima
