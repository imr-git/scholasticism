import Scholasticism.Aquinas.HabituationTheRemovedSupportAndTheOccasionOfPride

namespace Aquinas.MoralIdentityAndTheAccumulationOfLesserFaults

/-- I-II.88.4, arg. 1. Augustine illustrates the warning by a ship flooded gradually. An inference that each component kills would need a distributive premise. -/
theorem augustines_warning_about_many_neglected_faults_has_a_plural_subject_whose_effect_need_not_belong_to_each_single_fault
    {A : Type}
    (fault : A)
    (inSeries killsAlone : A → Prop)
    (neglected fatalCourse : Prop)
    (part : inSeries fault)
    (small : ¬ killsAlone fault)
    (neglect : neglected)
    (source : neglected → fatalCourse) :
    (fatalCourse ∧ ¬ killsAlone fault) ∧ ¬ (∀ a, inSeries a → killsAlone a) := ⟨⟨source neglect,small⟩,fun h => small (h _ part)⟩

/-- I-II.88.4, ad 1. Aquinas reads Augustine as describing how neglected faults may prepare a later grave act. The earlier acts and that act retain different moral descriptions. -/
theorem treating_a_series_as_a_disposition_preserves_the_difference_between_the_warning_and_an_identity_of_acts
    {A : Type}
    (earlier later : A)
    (retains turns : A → Prop)
    (prepares : A → A → Prop)
    (earlierOrder : retains earlier)
    (endLost : turns later)
    (distinction : ∀ a, retains a → ¬ turns a)
    (preparation : prepares earlier later) :
    (prepares earlier later ∧ earlier ≠ later) ∧ ¬ turns earlier := by
  have n := distinction _ earlierOrder
  exact ⟨⟨preparation,fun eq => n (eq.symm ▸ endLost)⟩,n⟩

/-- I-II.88.4, arg. 2. The objection treats the movement before consent and the movement after consent as one. Its first premise establishes continuity under a natural description. -/
theorem a_single_natural_movement_can_span_two_times_with_different_attributions_of_consent
    {T M : Type}
    (before after : T)
    (motion : T → M)
    (consent : T → Prop)
    (continuity : motion before = motion after)
    (succession : ¬ consent before ∧ consent after) :
    (motion before = motion after ∧ before ≠ after) ∧ ¬ (∀ s t, motion s = motion t → (consent s ↔ consent t)) := ⟨⟨continuity,fun eq => succession.1 (eq.symm ▸ succession.2)⟩,fun h => succession.1 ((h _ _ continuity).mpr succession.2)⟩

/-- I-II.88.4, ad 2. The reply changes the unit of analysis to the operation of the consenting faculty. -/
theorem the_later_act_of_rational_consent_cannot_be_identical_with_the_earlier_sensory_motion_lacking_consent
    {A : Type}
    (movement approval : A)
    (consents grave : A → Prop)
    (before : ¬ consents movement)
    (later : consents approval)
    (species : ∀ a, consents a → grave a) :
    movement ≠ approval ∧ grave approval := ⟨fun eq => before (eq.symm ▸ later),species _ later⟩

/-- I-II.88.4, arg. 3. The medical analogy supplies one bearer and two times. Its valid conclusion concerns a lasting disposition. -/
theorem the_same_disease_can_persist_after_the_loss_of_its_former_curability
    {T D : Type}
    (first last : T)
    (ailment : D)
    (curable : D → T → Prop)
    (incipient : curable ailment first)
    (advanced : ¬ curable ailment last) :
    first ≠ last ∧ (∃ d, curable d first ∧ ¬ curable d last) := ⟨fun eq => advanced (eq ▸ incipient),⟨_,incipient,advanced⟩⟩

/-- I-II.88.4, ad 3. The physical disease persists through the change. Repeating an act after its completion supplies another occurrence. -/
theorem a_persistent_ailment_and_a_completed_act_differ_about_the_availability_of_the_original_bearer_at_a_later_time
    {X : Type}
    (disease act : X)
    (laterPresent canChangeLater : X → Prop)
    (persists : laterPresent disease)
    (ceased : ¬ laterPresent act)
    (condition : ∀ x, canChangeLater x → laterPresent x) :
    (laterPresent disease ∧ ¬ canChangeLater act) ∧ disease ≠ act := ⟨⟨persists,fun h => ceased (condition _ h)⟩,fun eq => ceased (eq ▸ persists)⟩

/-- I-II.88.4, arg. 4. The objection applies a premise taken from the development of one habit to every order of preparation. -/
theorem treating_every_disposition_as_an_earlier_stage_of_the_habit_it_prepares_would_make_preparation_sufficient_for_conversion
    {X : Type}
    (disposition habit : X)
    (prepares canBecome : X → X → Prop)
    (order : prepares disposition habit)
    (assimilation : ∀ x y, prepares x y → canBecome x y) :
    canBecome disposition habit := assimilation _ _ order

/-- I-II.88.4, ad 4. The completion of knowledge retains the species. An accidental disposition for a substantial form lacks this premise. -/
theorem growth_of_incomplete_knowledge_within_one_species_and_preparation_for_a_form_of_another_kind_support_different_inferences
    {X K : Type}
    (rudiment science quality form : X)
    (kind : X → K)
    (prepares : X → X → Prop)
    (growth : kind rudiment = kind science)
    (other : kind quality ≠ kind form)
    (order : prepares quality form) :
    (kind rudiment = kind science ∧ prepares quality form) ∧ ¬ (∀ x y, prepares x y → kind x = kind y) := ⟨⟨growth,order⟩,fun h => other (h _ _ order)⟩

/-- I-II.88.4, s. c.. The counterargument isolates duration as a dimension of the debt. An identification would make the same debt temporal and enduring in that respect. -/
theorem the_temporal_debt_of_a_lesser_fault_cannot_itself_have_the_enduring_duration_used_to_characterize_mortal_fault
    {D : Type}
    (lesser greater : D)
    (temporal enduring : D → Prop)
    (limited : temporal lesser)
    (perpetual : enduring greater)
    (opposition : ∀ d, temporal d → ¬ enduring d) :
    lesser ≠ greater ∧ ¬ enduring lesser := ⟨fun eq => opposition _ limited (eq.symm ▸ perpetual),opposition _ limited⟩

/-- I-II.88.4, co.. A change of will distinguishes two moral acts inside one outward course. No member of a collection wholly retaining the end supplies the contrary choice merely by being counted. -/
theorem a_continuous_external_course_can_contain_distinct_moral_acts_and_a_collection_of_end_preserving_acts_lacks_an_act_of_aversion
    {A K : Type}
    (first last : A)
    (course : A → K)
    (turns retains included : A → Prop)
    (sameCourse : course first = course last)
    (earlier : included first)
    (later : turns last)
    (limits : ∀ a, included a → retains a)
    (opposition : ∀ a, retains a → ¬ turns a) :
    (course first = course last ∧ first ≠ last) ∧ (¬ (∃ a, included a ∧ turns a)) ∧ ¬ included last := by
  have n := Aquinas.MoralVenialMortal.aggregation_alone_cannot_supply_aversion_from_the_end included retains turns limits opposition
  have absent := fun h => n ⟨last,h,later⟩
  exact ⟨⟨sameCourse,fun eq => absent (eq ▸ earlier)⟩,n,absent⟩

end Aquinas.MoralIdentityAndTheAccumulationOfLesserFaults
