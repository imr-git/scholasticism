import Scholasticism.Aquinas.WithdrawalOfAGiftAndTheNonbeingOfItsRecipient

namespace Aquinas.Prima

/-- ST I. 104.4, arg. 1 In what way does an end answer to a beginning?. -/
theorem correspondence_of_end_and_beginning_does_not_by_itself_require_a_final_state_with_no_created_beings
    (Stage : Type)
    (before finalStage : Stage)
    (existsCreature manifestsPower : Stage → Prop)
    (origin : ¬ existsCreature before)
    (conservation : existsCreature finalStage)
    (sign : manifestsPower before ∧ manifestsPower finalStage)
    : (manifestsPower before ↔ manifestsPower finalStage) ∧ ¬ (existsCreature before ↔ existsCreature finalStage) := by
  exact ⟨⟨fun _ => sign.2,fun _ => sign.1⟩,fun e => origin (e.2 conservation)⟩

/-- ST I. 104.4, arg. 2 Aristotle on finite power. -/
theorem a_finite_created_power_would_limit_duration_only_if_continued_existence_had_to_be_supplied_by_that_very_power
    (Time : Type)
    (finiteReception perpetualSource : Prop)
    (supported : Time → Prop)
    (recipient : finiteReception)
    (cause : perpetualSource)
    (reach : perpetualSource → (∀ t, supported t))
    : finiteReception ∧ (∀ t, supported t) ∧ ¬ (∃ t, ¬ supported t) := by
  have s := reach cause
  exact ⟨recipient,s,fun ⟨t,n⟩ => n (s t)⟩

/-- ST I. 104.4, arg. 3 Forms and accidents. -/
theorem a_form_ceasing_to_be_actual_does_not_entail_the_disappearance_of_the_subjects_capacity_for_that_form
    (Stage : Type)
    (earlier afterward : Stage)
    (actual possibleInSubject hasMaterialPart : Stage → Prop)
    (original : actual earlier)
    (loss : ¬ actual afterward)
    (potency : possibleInSubject afterward)
    (immaterialPart : ¬ hasMaterialPart afterward)
    : (¬ actual afterward ∧ possibleInSubject afterward ∧ ¬ hasMaterialPart afterward) ∧ earlier ≠ afterward := by
  exact ⟨⟨loss,potency,immaterialPart⟩,fun e => loss (e ▸ original)⟩

/-- ST I. 104.4, s. c. What endures according to Ecclesiastes?. -/
theorem ecclesiastess_statement_that_gods_work_endures_requires_an_identification_of_the_work_counted_before_it_excludes_the_loss_of_every_individual_form
    (Stage : Type)
    (earlier later : Stage)
    (enduringSubject individualForm : Stage → Prop)
    (preservation : ∀ t, enduringSubject t)
    (change : individualForm earlier ∧ ¬ individualForm later)
    : (enduringSubject earlier ∧ enduringSubject later) ∧ ¬ (∀ t, enduringSubject t → individualForm t) := by
  exact ⟨⟨preservation _,preservation _⟩,fun all => change.2 (all _ (preservation _))⟩

/-- ST I. 104.4, co. Two classes of creature. -/
theorem the_material_and_immaterial_branches_exclude_natural_annihilation_for_different_reasons
    (Being : Type)
    (immaterial material potencyForNonbeing matterRemains naturalAnnihilation : Being → Prop)
    (kinds : ∀ x, immaterial x ∨ material x)
    (spirit : ∀ x, immaterial x → ¬ potencyForNonbeing x)
    (body : ∀ x, material x → matterRemains x)
    (need : ∀ x, naturalAnnihilation x → potencyForNonbeing x ∧ ¬ matterRemains x)
    : ∀ x, ¬ naturalAnnihilation x := by
  intro x a
  exact (kinds _).elim (fun i => spirit _ i (need _ a).1) (fun m => (need _ a).2 (body _ m))

/-- ST I. 104.4, co. What the appeal to spiritual gifts adds. -/
theorem excluding_actual_annihilation_requires_both_the_natural_argument_and_a_further_premise_about_extraordinary_divine_action
    (Being : Type)
    (annihilated naturalLoss extraordinaryLoss lossManifestsGrace : Being → Prop)
    (cases : ∀ x, annihilated x → naturalLoss x ∨ extraordinaryLoss x)
    (nature : ∀ x, ¬ naturalLoss x)
    (gifts : ∀ x, extraordinaryLoss x → lossManifestsGrace x)
    (special : ∀ x, lossManifestsGrace x → ¬ extraordinaryLoss x)
    : ¬ (∃ x, annihilated x) := by
  have n : ∀ x, ¬ extraordinaryLoss x := fun x m => special x (gifts x m) m
  exact natural_corruption_and_supernatural_manifestation_do_not_entail_annihilation Being annihilated naturalLoss extraordinaryLoss cases nature n

/-- ST I. 104.4, ad 1 Two different manifestations of power. -/
theorem the_creation_of_a_previously_absent_work_and_the_upholding_of_an_existing_work_can_both_manifest_the_givers_power
    (Phase : Type)
    (origin continuation : Phase)
    (gives sustains manifests : Phase → Prop)
    (creation : gives origin)
    (preservation : sustains continuation)
    (makingKnown : ∀ p, gives p → manifests p)
    (maintaining : ∀ p, sustains p → manifests p)
    : (gives origin ∧ manifests origin) ∧ (sustains continuation ∧ manifests continuation) := by
  exact ⟨⟨creation,makingKnown _ creation⟩,preservation,maintaining _ preservation⟩

/-- ST I. 104.4, ad 2 Active and receptive power. -/
theorem a_finite_receiver_without_a_contrary_and_a_corruptible_receiver_can_have_different_durations_under_the_same_unbounded_source
    (Thing Stage : Type)
    (spirit body : Thing)
    (late : Stage)
    (finite : Thing → Prop)
    (hindered receives : Thing → Stage → Prop)
    (limits : finite spirit ∧ finite body)
    (unimpeded : ∀ t, ¬ hindered spirit t)
    (opposed : hindered body late)
    (source : ∀ x t, ¬ hindered x t → receives x t)
    (barrier : ∀ x t, hindered x t → ¬ receives x t)
    : (finite spirit ∧ (∀ t, receives spirit t)) ∧ (finite body ∧ ¬ receives body late) ∧ spirit ≠ body := by
  have always := fun t => source spirit t (unimpeded t)
  have stopped := barrier _ _ opposed
  exact ⟨⟨limits.1,always⟩,⟨limits.2,stopped⟩,fun e => stopped (e ▸ always late)⟩

/-- ST I. 104.4, ad 3 What remains of a lost form. -/
theorem potential_persistence_in_a_subject_requires_no_surviving_constituent_of_the_lost_form_or_accident
    (Form Material : Type)
    (lost : Form)
    (subject : Material)
    (actual : Form → Prop)
    (possibleIn survivingPart : Form → Material → Prop)
    (loss : ¬ actual lost)
    (capacity : possibleIn lost subject)
    (parts : ∀ p, ¬ survivingPart lost p)
    : (¬ actual lost ∧ (∃ m, possibleIn lost m)) ∧ ¬ (∃ p, survivingPart lost p) := by
  exact ⟨⟨loss,⟨subject,capacity⟩⟩,fun ⟨p,h⟩ => parts _ h⟩

end Aquinas.Prima
