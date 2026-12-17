import Scholasticism.Aquinas.TheLightOfJudgmentAndTheNaturalHistoryOfAnimals

namespace Aquinas.Prima

/-- ST I. 84.6, arg. 1 The growth of hair in the first argument. -/
theorem the_change_of_a_sensed_body_excludes_a_permanently_fixed_measurement_without_excluding_a_stable_judgment_about_its_change
    (Time : Type)
    (early late : Time)
    (length : Time → Nat)
    (growth : length early < length late)
    : ¬ (∃ n, ∀ t, length t = n) ∧ (∃ s t, length s < length t) := by
  constructor
  · rintro ⟨n,h⟩
    have same := (h early).trans (h late).symm
    omega
  · exact ⟨early,late,growth⟩

/-- ST I. 84.6, arg. 1 Augustine’s independent argument from dreams. -/
theorem the_same_sensible_appearance_in_waking_and_dreaming_cannot_by_itself_indicate_whether_the_object_is_present
    (Case Appearance : Type)
    (waking dream : Case)
    (appearance : Case → Appearance)
    (present : Case → Prop)
    (matchCase : appearance waking = appearance dream)
    (contrast : present waking ∧ ¬ present dream)
    : ¬ (∃ judge : Appearance → Prop, ∀ c, judge (appearance c) ↔ present c) := by
  rintro ⟨judge,h⟩
  have w := (h waking).2 contrast.1
  rw [matchCase] at w
  exact contrast.2 ((h dream).1 w)

/-- ST I. 84.6, arg. 2 The body as messenger in Augustine. -/
theorem the_spirit_forming_its_image_after_a_first_sight_does_not_entail_the_absence_of_external_notice
    (Stage : Type)
    (seeing remembering : Stage)
    (objectPresent hasImage receivesNotice : Stage → Prop)
    (firstSight : objectPresent seeing ∧ receivesNotice seeing)
    (memoryCase : ¬ objectPresent remembering ∧ hasImage remembering)
    (formation : ∀ s, receivesNotice s → hasImage s)
    : (hasImage seeing ∧ hasImage remembering) ∧ ¬ (∀ s, hasImage s → objectPresent s) ∧ seeing ≠ remembering := by
  exact ⟨⟨formation _ firstSight.2,memoryCase.2⟩,fun all => memoryCase.1 (all _ memoryCase.2),fun e => memoryCase.1 (e ▸ firstSight.1)⟩

/-- ST I. 84.6, arg. 3 The range of a complete cause. -/
theorem a_truth_about_objects_beyond_sense_refutes_the_sufficiency_of_a_purely_sensory_source_only_with_a_range_premise
    (Content : Type)
    (truth : Content)
    (understood sensed usesImage : Content → Prop)
    (completeBySense : Prop)
    (instanceCase : understood truth ∧ ¬ sensed truth)
    (limitation : ∀ x, completeBySense → understood x → sensed x)
    (occasion : usesImage truth)
    : ¬ completeBySense ∧ (understood truth ∧ usesImage truth) := by
  exact ⟨fun c => instanceCase.2 (limitation _ c instanceCase.1),instanceCase.1,occasion⟩

/-- ST I. 84.6, s. c. Aristotle on the origin of learning. -/
theorem repeated_perceptions_may_give_one_experience_while_a_further_step_forms_the_general_judgment
    (Case : Type)
    (callias socrates : Case)
    (helped remembered fitsKind : Case → Prop)
    (hasExperience universalArt : Prop)
    (persons : callias ≠ socrates)
    (successes : helped callias ∧ helped socrates)
    (retained : ∀ x, helped x → remembered x)
    (repetition : remembered callias → remembered socrates → hasExperience)
    (rule : (∀ x, fitsKind x → helped x) → universalArt)
    : hasExperience ∧ ((∀ x, fitsKind x → helped x) → universalArt) ∧ (∃ x y, x ≠ y ∧ remembered x ∧ remembered y) := by
  have c := retained _ successes.1
  have s := retained _ successes.2
  exact ⟨repetition c s,rule,⟨callias,socrates,persons,c,s⟩⟩

/-- ST I. 84.6, co. The images attributed to Democritus. -/
theorem a_thought_of_truth_itself_is_a_counterexample_to_the_universal_account_in_terms_of_an_incoming_bodily_image
    (Thought Body : Type)
    (truth : Thought)
    (conceived : Thought → Prop)
    (film : Body → Thought → Prop)
    (discussion : conceived truth)
    (immaterial : ¬ (∃ b, film b truth))
    : ¬ (∀ t, conceived t → (∃ b, film b t)) ∧ (∃ t, conceived t ∧ (∀ b, ¬ film b t)) := by
  exact ⟨fun all => immaterial (all _ discussion),⟨truth,discussion,fun b h => immaterial ⟨b,h⟩⟩⟩

/-- ST I. 84.6, co. External notice and an internal formation. -/
theorem the_platonic_report_makes_the_change_of_an_organ_a_prompt_while_an_internal_power_forms_the_likeness
    (Subject : Type)
    (body organ soul : Subject)
    (alters prompts forms : Subject → Subject → Prop)
    (impression : alters body organ)
    (notice : ∀ x, alters x organ → prompts organ soul)
    (response : ∀ x, prompts x soul → forms soul soul)
    (restriction : ¬ forms body soul)
    : (prompts organ soul ∧ forms soul soul) ∧ ¬ (∀ x, alters x organ → forms x soul) := by
  have h := notice _ impression
  exact ⟨⟨h,response _ h⟩,fun all => restriction (all _ impression)⟩

/-- ST I. 84.6, co. What Aquinas calls Aristotle’s middle way. -/
theorem sense_as_a_joint_act_and_understanding_as_organ_independent_give_different_direct_targets_for_the_same_sensible_cause
    (Faculty : Type)
    (sense intellect : Faculty)
    (usesOrgan affectedByBody : Faculty → Prop)
    (senseCase : usesOrgan sense ∧ affectedByBody sense)
    (intellectCase : ¬ usesOrgan intellect)
    (directRule : ∀ f, affectedByBody f → usesOrgan f)
    : (affectedByBody sense ∧ ¬ affectedByBody intellect) ∧ sense ≠ intellect := by
  have n := fun h => intellectCase (directRule _ h)
  exact ⟨⟨senseCase.2,n⟩,fun e => intellectCase (e ▸ senseCase.1)⟩

/-- ST I. 84.6, co. The phantasm as a material contribution. -/
theorem an_image_can_supply_a_determinate_content_to_abstraction_without_being_a_sufficient_cause_of_actual_understanding
    (Image Content : Type)
    (image : Image)
    (kind : Content)
    (sensible : Image → Prop)
    (represents : Image → Content → Prop)
    (abstracted actual : Content → Prop)
    (sufficient : Image → Prop)
    (sensory : sensible image)
    (determinate : represents image kind)
    (agent : ∀ i f, sensible i → represents i f → abstracted f)
    (reception : ∀ f, abstracted f → actual f)
    (incompleteCause : ∀ i f, represents i f → abstracted f → ¬ sufficient i)
    : (actual kind ∧ ¬ sufficient image) ∧ (∃ i, sensible i ∧ represents i kind ∧ ¬ sufficient i) := by
  have h := sensory_origin_and_intellectual_actualization_both_contribute Image Content image kind sensible represents abstracted actual sufficient sensory determinate agent reception incompleteCause
  exact ⟨h,⟨image,sensory,determinate,h.2⟩⟩

/-- ST I. 84.6, ad 1 What the light of intellect contributes. -/
theorem a_discriminating_intellectual_judgment_can_use_sensory_evidence_which_alone_cannot_distinguish_a_dream
    (Case Appearance : Type)
    (waking dream : Case)
    (appearance : Case → Appearance)
    (verified : Case → Prop)
    (same : appearance waking = appearance dream)
    (evidence : verified waking ∧ ¬ verified dream)
    : waking ≠ dream ∧ ¬ (∃ f : Appearance → Prop, ∀ c, f (appearance c) ↔ verified c) := by
  have h := the_same_sensible_appearance_in_waking_and_dreaming_cannot_by_itself_indicate_whether_the_object_is_present Case Appearance waking dream appearance verified same evidence
  exact ⟨fun e => evidence.2 (e ▸ evidence.1),h⟩

/-- ST I. 84.6, ad 2 Two operations of imagination. -/
theorem forming_a_new_combination_of_seen_parts_does_not_entail_having_previously_sensed_the_whole_compound
    (Part Image : Type)
    (gold mountain : Part)
    (goldenMountain : Image)
    (sensedPart : Part → Prop)
    (sensedWhole formsImage : Image → Prop)
    (combines : Part → Part → Image → Prop)
    (memories : sensedPart gold ∧ sensedPart mountain)
    (composition : combines gold mountain goldenMountain)
    (builds : ∀ x y i, sensedPart x → sensedPart y → combines x y i → formsImage i)
    (unseen : ¬ sensedWhole goldenMountain)
    : (formsImage goldenMountain ∧ ¬ sensedWhole goldenMountain) ∧ ¬ (∀ i, formsImage i → sensedWhole i) := by
  have h := builds _ _ _ memories.1 memories.2 composition
  exact ⟨⟨h,unseen⟩,fun all => unseen (all _ h)⟩

/-- ST I. 84.6, ad 3 Contribution and total causality. -/
theorem the_range_of_a_contributing_sensory_power_can_be_narrower_than_the_range_of_intellectual_judgment
    (Content : Type)
    (sensible truth : Content)
    (sensed understood : Content → Prop)
    (supports : Content → Content → Prop)
    (basis : sensed sensible ∧ supports sensible truth)
    (judgment : understood truth ∧ ¬ sensed truth)
    : (∃ x, sensed x ∧ supports x truth) ∧ ¬ (∀ x, understood x → sensed x) ∧ sensible ≠ truth := by
  exact ⟨⟨sensible,basis⟩,fun all => judgment.2 (all _ judgment.1),fun e => judgment.2 (e ▸ basis.1)⟩

end Aquinas.Prima
