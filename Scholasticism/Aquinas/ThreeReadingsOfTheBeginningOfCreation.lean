import Scholasticism.Aquinas.TheWorldsBeginningAsAnArticleOfFaith

namespace Aquinas.Prima

/-- ST I. 46.3, arg. 1 Does time measure the creation of a substance. -/
theorem denying_temporal_measure_excludes_an_origin_with_time_only_if_measuring_and_beginning_with_are_equated
    (Kind : Type)
    (production : Kind)
    (measuredInTime beginsWithTime : Kind → Prop)
    (substance : ¬ measuredInTime production)
    (identification : ∀ x, beginsWithTime x → measuredInTime x)
    : ¬ beginsWithTime production ∧ ¬ (beginsWithTime production ∧ ¬ measuredInTime production) := by
  have no := fun h => substance (identification _ h)
  exact ⟨no,fun pair => no pair.1⟩

/-- ST I. 46.3, arg. 2 The inference from becoming to having been in process. -/
theorem requiring_an_earlier_phase_in_every_coming_to_be_rules_out_a_creation_at_the_first_boundary
    (Kind : Type)
    (start : Kind)
    (produced earlierPhase : Kind → Prop)
    (first : ¬ earlierPhase start)
    (extendsToEveryMaking : ∀ t, produced t → earlierPhase t)
    : ¬ produced start ∧ ¬ (produced start ∧ ¬ earlierPhase start) := by
  have no := fun h => first (extendsToEveryMaking _ h)
  exact ⟨no,fun pair => no pair.1⟩

/-- ST I. 46.3, arg. 3 An interval and its endpoint. -/
theorem the_divisibility_of_a_duration_excludes_identifying_the_whole_with_its_indivisible_start
    (Kind : Type)
    (interval firstInstant : Kind)
    (divisible : Kind → Prop)
    (duration : divisible interval)
    (boundary : ¬ divisible firstInstant)
    : interval ≠ firstInstant ∧ ((interval = firstInstant) → False) := by
  have different := fun (eq : interval = firstInstant) => boundary (eq ▸ duration)
  exact ⟨different,different⟩

/-- ST I. 46.3, s. c. The biblical premise. -/
theorem the_independent_opening_sentence_in_genesis_supplies_a_creator_without_itself_listing_the_four_first_creatures
    (Kind Person : Type)
    (heavens earth beginning : Kind)
    (god : Person)
    (createsAt : Person → Kind → Kind → Prop)
    (created : Kind → Prop)
    (genesis : createsAt god heavens beginning ∧ createsAt god earth beginning)
    (reading : ∀ a x t, createsAt a x t → created x)
    : (created heavens ∧ created earth) ∧ (∃ a t, createsAt a heavens t ∧ createsAt a earth t) := ⟨⟨reading _ _ _ genesis.1,reading _ _ _ genesis.2⟩,⟨god,beginning,genesis⟩⟩

/-- ST I. 46.3, s. c. The Hebrew opening in another line of interpretation. -/
theorem an_opening_scene_that_mentions_water_without_reporting_its_origin_does_not_by_itself_list_the_whole_order_of_creation
    (Kind : Type)
    (water : Kind)
    (presentInOpening originReported creature : Kind → Prop)
    (opening : presentInOpening water ∧ ¬ originReported water)
    (divineCreation : creature water)
    : (creature water ∧ presentInOpening water) ∧ ¬ (∀ x, presentInOpening x → originReported x) := ⟨⟨divineCreation,opening.1⟩,fun chronology => opening.2 (chronology _ opening.1)⟩

/-- ST I. 46.3, co. Augustine’s three questions and Aquinas’s three applications. -/
theorem three_readings_of_genesis_answer_different_errors_about_time_the_exemplar_and_created_mediation
    (Kind : Type)
    (temporal inWord firstOfAll eternalWorld dualPrinciples priorMediators : Kind)
    (counters : Kind → Kind)
    (possibleReading : Kind → Prop)
    (mapping : (counters temporal = eternalWorld ∧ counters inWord = dualPrinciples) ∧ counters firstOfAll = priorMediators)
    (different : (eternalWorld ≠ dualPrinciples ∧ eternalWorld ≠ priorMediators) ∧ dualPrinciples ≠ priorMediators)
    (readings : possibleReading temporal ∧ possibleReading inWord ∧ possibleReading firstOfAll)
    : ((temporal ≠ inWord ∧ temporal ≠ firstOfAll) ∧ inWord ≠ firstOfAll) ∧ (possibleReading temporal ∧ possibleReading inWord ∧ possibleReading firstOfAll) := by
  have one := fun eq => different.1.1 (mapping.1.1.symm.trans ((congrArg counters eq).trans mapping.1.2))
  have two := fun eq => different.1.2 (mapping.1.1.symm.trans ((congrArg counters eq).trans mapping.2))
  have three := fun eq => different.2 (mapping.1.2.symm.trans ((congrArg counters eq).trans mapping.2))
  exact ⟨⟨⟨one,two⟩,three⟩,readings⟩

/-- ST I. 46.3, co. Created in Wisdom. -/
theorem one_exemplar_for_every_created_nature_excludes_two_exclusive_created_domains
    (Person Kind : Type)
    (word : Person)
    (allegedNature : Kind)
    (creature : Kind → Prop)
    (hasExemplar : Kind → Person → Prop)
    (assignedToOther : Kind → Prop)
    (universal : ∀ x, creature x → hasExemplar x word)
    (created : creature allegedNature)
    (other : assignedToOther allegedNature)
    : (assignedToOther allegedNature ∧ hasExemplar allegedNature word) ∧ ¬ (∀ x, assignedToOther x → ¬ hasExemplar x word) := by
  have image := universal _ created
  exact ⟨⟨other,image⟩,fun division => division _ other image⟩

/-- ST I. 46.3, co. The four things at the first beginning. -/
theorem the_shared_beginning_of_angel_and_matter_excludes_the_earlier_time_required_by_the_proposed_mediation
    (Person : Type)
    (heaven matter time angel : Person)
    (starts : Person → Nat)
    (nobler : Person → Person → Prop)
    (group : (starts heaven = starts matter ∧ starts time = starts matter) ∧ starts angel = starts matter)
    (rank : nobler angel matter)
    : (nobler angel matter ∧ ¬ (starts angel < starts matter)) ∧ (starts heaven = starts angel ∧ starts time = starts angel) := by
  have order := Lombard.priority_in_dignity_need_not_be_priority_in_time angel matter starts nobler rank group.2
  exact ⟨order,group.1.1.trans group.2.symm,group.1.2.trans group.2.symm⟩

/-- ST I. 46.3, co. The extension of before all in manuscript B. -/
theorem priority_to_all_ages_alone_does_not_establish_priority_to_every_proposed_created_mediator
    (Kind : Type)
    (mediator : Kind)
    (age outsideFirstGroup earlierThan : Kind → Prop)
    (subset : ∀ x, age x → outsideFirstGroup x)
    (beforeAges : ∀ x, age x → earlierThan x)
    (candidate : outsideFirstGroup mediator ∧ ¬ age mediator)
    (limit : ¬ earlierThan mediator)
    : ((∀ x, outsideFirstGroup x → earlierThan x) → (∀ x, age x → earlierThan x)) ∧ ((∀ x, age x → earlierThan x) ∧ ¬ (∀ x, outsideFirstGroup x → earlierThan x)) := ⟨fun broad x h => broad x (subset x h),beforeAges,fun broad => limit (broad _ candidate.1)⟩

/-- ST I. 46.3, ad 1 Created with time. -/
theorem sharing_times_origin_does_not_make_a_substances_production_measured_by_an_existing_interval
    (Kind : Type)
    (world time : Kind)
    (beginsAt : Kind → Nat)
    (measuredByInterval : Kind → Prop)
    (together : beginsAt world = beginsAt time)
    (ontological : ¬ measuredByInterval world)
    : (beginsAt world = beginsAt time ∧ ¬ measuredByInterval world) ∧ ¬ (∀ x, beginsAt x = beginsAt time → measuredByInterval x) := ⟨⟨together,ontological⟩,fun rule => ontological (rule _ together)⟩

/-- ST I. 46.3, ad 2 Aristotle’s statement applies within motion. -/
theorem an_earlier_stage_is_required_for_a_motion_but_need_not_exist_for_creation_without_a_transition
    (Kind : Type)
    (creation : Kind)
    (motion endOfMotion earlierProcess produced : Kind → Prop)
    (production : produced creation)
    (independent : ¬ motion creation ∧ ¬ endOfMotion creation)
    (scope : ∀ x, earlierProcess x → motion x ∨ endOfMotion x)
    : (produced creation ∧ ¬ earlierProcess creation) ∧ ¬ (∀ x, produced x → earlierProcess x) := by
  have no := fun h => (scope _ h).elim independent.1 independent.2
  exact ⟨⟨production,no⟩,fun rule => no (rule _ production)⟩

/-- ST I. 46.3, ad 3 Beginning at the first now. -/
theorem a_duration_can_begin_at_a_boundary_while_extending_beyond_that_boundary
    (Kind : Type)
    (first later : Kind)
    (liesInDuration : Kind → Prop)
    (before : Kind → Kind → Prop)
    (range : liesInDuration first ∧ liesInDuration later)
    (advance : before first later)
    (strict : ∀ x, ¬ before x x)
    : (liesInDuration first ∧ (∃ x, liesInDuration x ∧ x ≠ first)) ∧ ¬ (∀ x, liesInDuration x → x = first) := by
  have different := fun (eq : later = first) => strict first (eq ▸ advance)
  exact ⟨⟨range.1,⟨later,range.2,different⟩⟩,fun single => different (single _ range.2)⟩

end Aquinas.Prima
