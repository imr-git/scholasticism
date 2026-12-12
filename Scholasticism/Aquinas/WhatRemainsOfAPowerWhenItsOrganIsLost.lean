import Scholasticism.Aquinas.OnePowerAsTheEndOrPreparationOfAnother
import Scholasticism.Aquinas.SupplementSensationAndAffliction
import Scholasticism.Lombard.DegreesOfBeatitudeAndFinalWillArguments

namespace Aquinas.Prima

/-- ST I. 77.8, arg. 1 What the catalogue claims. -/
theorem the_list_of_powers_carried_away_would_include_actual_sensation_if_every_item_were_retained_in_the_same_actual_mode
    (Kind : Type)
    (sense intellect : Kind)
    (listed carried actual : Kind → Prop)
    (entries : listed sense ∧ listed intellect)
    (testimony : ∀ p, listed p → carried p)
    (reading : ∀ p, carried p → actual p)
    : (actual sense ∧ actual intellect) ∧ (∀ p, listed p → actual p) := by
  have h := fun p l => reading p (testimony p l)
  exact ⟨⟨h _ entries.1,h _ entries.2⟩,h⟩

/-- ST I. 77.8, arg. 2 The inseparability of a natural property. -/
theorem permanence_of_a_property_yields_permanence_of_sense_in_the_soul_only_if_that_is_its_own_subject
    (Person Kind : Type)
    (soul : Person)
    (vision : Kind)
    (survives : Person → Prop)
    (belongs remains : Kind → Person → Prop)
    (subsistence : survives soul)
    (assignment : belongs vision soul)
    (persistence : ∀ p x, belongs p x → survives x → remains p x)
    : remains vision soul ∧ (∃ p, belongs p soul ∧ remains p soul) := by
  have h := persistence _ _ assignment subsistence
  exact ⟨h,⟨vision,assignment,h⟩⟩

/-- ST I. 77.8, arg. 3 Aristotle’s old man with a young eye. -/
theorem restored_vision_with_a_young_eye_excludes_irreversible_loss_before_death_but_needs_an_extra_premise_to_reach_survival_after_death
    (Kind : Type)
    (aged repaired separated : Kind)
    (works alive survives : Kind → Prop)
    (decline : alive aged ∧ ¬ works aged)
    (restored : alive repaired ∧ works repaired)
    (extension : (∃ x, alive x ∧ works x) → survives separated)
    : (aged ≠ repaired ∧ works repaired) ∧ survives separated := by
  exact ⟨⟨fun e => decline.2 (e ▸ restored.2),restored.2⟩,extension ⟨repaired,restored⟩⟩

/-- ST I. 77.8, arg. 4 The rich man addressed in Luke. -/
theorem abrahams_instruction_to_remember_requires_a_sensory_faculty_only_if_every_remembrance_uses_sensory_memory
    (Kind : Type)
    (richMan : Kind)
    (remembers sensoryMemory : Kind → Prop)
    (allSensory : Prop)
    (parable : remembers richMan)
    (oneMeaning : ∀ s, remembers s → sensoryMemory s)
    (extension : sensoryMemory richMan → allSensory)
    : sensoryMemory richMan ∧ allSensory := by
  have h := oneMeaning _ parable
  exact ⟨h,extension h⟩

/-- ST I. 77.8, arg. 5 Joy and sorrow according to what one receives. -/
theorem the_sorrow_and_joy_of_separated_souls_require_sensory_appetite_only_if_no_other_appetite_can_account_for_them
    (Kind : Type)
    (rewarded punished : Kind)
    (joy sorrow sensory : Kind → Prop)
    (states : joy rewarded ∧ sorrow punished)
    (classification : ∀ x, joy x ∨ sorrow x → sensory x)
    : sensory rewarded ∧ sensory punished := by
  exact ⟨classification _ (Or.inl states.1),classification _ (Or.inr states.2)⟩

/-- ST I. 77.8, arg. 6 A likeness in sleep and after death. -/
theorem a_bodily_likeness_in_a_dream_and_after_death_does_not_alone_preserve_the_mode_of_imaginative_perception
    (Kind : Type)
    (dream separated : Kind)
    (image organic : Kind → Prop)
    (likeness : image dream ∧ image separated)
    (model : organic dream ∧ ¬ organic separated)
    : (image separated ∧ ¬ organic separated) ∧ dream ≠ separated ∧ ¬ (∀ t, image t → organic t) := by
  have h := Aquinas.Supplement.an_image_seen_in_sleep_is_a_counterpart_for_separated_knowledge_only_if_the_analogy_preserves_its_mode_of_cognition Kind dream separated image organic likeness model
  exact ⟨⟨likeness.2,model.2⟩,h.2,h.1⟩

/-- ST I. 77.8, s. c. What Gennadius assigns to the body and to the soul. -/
theorem the_bodys_need_for_the_soul_to_exercise_sense_and_the_souls_retention_of_reason_have_asymmetric_consequences
    (Kind : Type)
    (death : Kind)
    (joined bodilySensing reason : Kind → Prop)
    (separation : ¬ joined death)
    (dependence : ∀ t, bodilySensing t → joined t)
    (rational : reason death)
    : (reason death ∧ ¬ bodilySensing death) ∧ ¬ (∀ t, reason t → bodilySensing t) := by
  have n := fun h => separation (dependence _ h)
  exact ⟨⟨rational,n⟩,fun all => n (all _ rational)⟩

/-- ST I. 77.8, s. c. The further wording in Ecclesiastical Dogmas XVI. -/
theorem the_retention_of_an_awareness_named_sensus_need_not_entail_the_exercise_of_every_bodily_sense
    (Kind : Type)
    (separated : Kind)
    (awareness rational bodilySensing : Kind → Prop)
    (livingMind : awareness separated ∧ rational separated)
    (bodilyLimit : ¬ bodilySensing separated)
    : (awareness separated ∧ rational separated) ∧ ¬ (∀ s, awareness s → bodilySensing s) := by
  exact ⟨livingMind,fun all => bodilyLimit (all _ livingMind.1)⟩

/-- ST I. 77.8, co. What remains actually and what remains in its principle. -/
theorem sensory_power_can_remain_in_its_root_after_the_loss_of_its_subject_without_an_actual_exercise
    (Person Kind : Type)
    (vision : Kind)
    (compound soul : Person)
    (subjectOf rootOf : Kind → Person)
    (survives : Person → Prop)
    (actual rooted exercise : Kind → Prop)
    (subject : subjectOf vision = compound)
    (source : rootOf vision = soul)
    (lost : ¬ survives compound)
    (retained : survives soul)
    (inherence : ∀ p, actual p → survives (subjectOf p))
    (radical : ∀ p, survives (rootOf p) → rooted p)
    (operation : ∀ p, exercise p → actual p)
    : (¬ actual vision ∧ rooted vision ∧ ¬ exercise vision) ∧ ¬ (∀ p, rooted p → actual p) := by
  have h := a_sensory_power_remains_in_its_root_after_separation Kind Person vision compound soul subjectOf rootOf survives actual rooted subject source lost retained inherence radical
  exact ⟨⟨h.1,h.2,fun e => h.1 (operation _ e)⟩,fun all => h.1 (all _ h.2)⟩

/-- ST I. 77.8, co. The powers proper to the surviving soul. -/
theorem a_surviving_intellective_subject_retains_its_proper_powers_without_retaining_the_powers_of_the_destroyed_composite_in_the_same_way
    (Person Kind : Type)
    (soul body : Person)
    (intellect will sight : Kind)
    (subjectOf : Kind → Person)
    (survives : Person → Prop)
    (natural actual : Kind → Prop)
    (powers : natural intellect ∧ natural will)
    (intellectual : subjectOf intellect = soul ∧ subjectOf will = soul)
    (sensory : subjectOf sight = body)
    (separated : survives soul ∧ ¬ survives body)
    (permanence : ∀ p, natural p → survives (subjectOf p) → actual p)
    (inherence : ∀ p, actual p → survives (subjectOf p))
    : (actual intellect ∧ actual will) ∧ ¬ actual sight := by
  exact ⟨⟨permanence _ powers.1 (intellectual.1 ▸ separated.1),permanence _ powers.2 (intellectual.2 ▸ separated.1)⟩,fun s => separated.2 (sensory ▸ inherence _ s)⟩

/-- ST I. 77.8, ad 1 Aquinas’s two responses to On Spirit and Soul. -/
theorem an_unaccepted_authority_and_the_distinction_of_retention_in_a_root_leave_actual_retention_unestablished
    (Kind : Type)
    (catalogue : Kind)
    (attests authoritative supportsActual supportsRoot : Kind → Prop)
    (text : attests catalogue ∧ supportsRoot catalogue)
    (standing : ¬ authoritative catalogue)
    (test : ∀ x, supportsActual x → authoritative x)
    : (attests catalogue ∧ supportsRoot catalogue ∧ ¬ supportsActual catalogue) ∧ ¬ (∀ x, attests x → supportsActual x) := by
  have n := fun h => standing (test _ h)
  exact ⟨⟨text.1,text.2,n⟩,fun all => n (all _ text.1)⟩

/-- ST I. 77.8, ad 2 What a property is a property of. -/
theorem inseparability_from_the_proper_subject_does_not_transfer_a_property_to_the_surviving_source
    (Person Kind : Type)
    (composite soul : Person)
    (sight : Kind)
    (subject source : Kind → Person)
    (survives : Person → Prop)
    (bearer : subject sight = composite)
    (principle : source sight = soul)
    (death : ¬ survives composite ∧ survives soul)
    : (survives (source sight) ∧ ¬ survives (subject sight)) ∧ subject sight ≠ source sight := by
  have yes : survives (source sight) := principle ▸ death.2
  have no : ¬ survives (subject sight) := bearer ▸ death.1
  exact ⟨⟨yes,no⟩,fun e => no (e ▸ yes)⟩

/-- ST I. 77.8, ad 3 The unchanged principle and the aging organ. -/
theorem decline_in_bodily_performance_need_not_measure_a_decline_in_the_surviving_root_of_sight
    (Person Kind : Type)
    (aged young : Person)
    (root : Person → Kind)
    (strength : Person → Nat)
    (same : root aged = root young)
    (loss : strength aged < strength young)
    : (root aged = root young ∧ strength aged ≠ strength young) ∧ ¬ (∀ x y, root x = root y → strength x = strength y) := by
  have d := Nat.ne_of_lt loss
  exact ⟨⟨same,d⟩,fun all => d (all _ _ same)⟩

/-- ST I. 77.8, ad 4 Two senses of remembrance. -/
theorem intellectual_retention_can_extend_to_what_is_present_as_well_as_to_a_past_good_recalled_in_luke
    (Kind : Type)
    (present pastGood : Kind)
    (intellectual pastAsPast : Kind → Prop)
    (augustine : intellectual present ∧ ¬ pastAsPast present)
    (narrative : intellectual pastGood ∧ pastAsPast pastGood)
    : (intellectual pastGood ∧ pastAsPast pastGood) ∧ present ≠ pastGood ∧ ¬ (∀ x, intellectual x → pastAsPast x) := by
  have h := Aquinas.Supplement.an_intellectual_memory_extending_to_present_things_cannot_be_identified_with_sensory_memory_of_the_past_as_past Kind present intellectual pastAsPast augustine
  exact ⟨narrative,fun e => augustine.2 (e ▸ narrative.2),h⟩

/-- ST I. 77.8, ad 5 Intellectual appetite after separation. -/
theorem joy_in_an_act_of_will_can_be_affirmed_without_a_sensory_passion_in_a_bodily_organ
    (Kind : Type)
    (blessed : Kind)
    (joy movement passion : Kind → Prop)
    (intellectual : joy blessed ∧ ¬ movement blessed)
    (bodily : ∀ x, passion x → movement x)
    : (joy blessed ∧ ¬ passion blessed) ∧ ¬ (∀ x, joy x → passion x) := by
  have h := Aquinas.Supplement.an_act_of_will_can_ground_joy_without_the_motion_of_the_heart_required_for_a_sensory_passion Kind blessed joy movement passion intellectual bodily
  exact ⟨h,fun all => h.2 (all _ h.1)⟩

/-- ST I. 77.8, ad 6 Which point Augustine revisits. -/
theorem a_retraction_about_the_location_of_the_underworld_does_not_by_itself_withdraw_the_distinct_analogy_of_postmortem_imagery
    (Kind : Type)
    (location imagery : Kind)
    (mentionedAsWithdrawal openInquiry : Kind → Prop)
    (record : mentionedAsWithdrawal location ∧ ¬ mentionedAsWithdrawal imagery)
    (examination : openInquiry imagery)
    : (mentionedAsWithdrawal location ∧ openInquiry imagery ∧ ¬ mentionedAsWithdrawal imagery) ∧ location ≠ imagery ∧ ¬ (∀ x, openInquiry x → mentionedAsWithdrawal x) := by
  exact ⟨⟨record.1,examination,record.2⟩,fun e => record.2 (e ▸ record.1),fun all => record.2 (all _ examination)⟩

/-- ST I. 77.8, ad 6 The degree of certainty in Augustine and Lombard. -/
theorem the_contrast_of_lazarus_and_the_rich_man_can_be_certain_while_a_bodily_reading_of_the_vision_remains_open
    (Person Kind : Type)
    (dreamer : Kind)
    (richMan lazarus : Person)
    (seems image body : Kind → Prop)
    (inPain atRest : Person → Prop)
    (dream : seems dreamer)
    (likeness : ∀ x, seems x → image x)
    (immaterial : ¬ body dreamer)
    (distress : inPain richMan)
    (blessed : atRest lazarus)
    : (inPain richMan ∧ atRest lazarus) ∧ image dreamer ∧ ¬ (∀ x, image x → body x) := by
  have h := Lombard.the_certain_contrast_of_the_rich_man_and_lazarus_does_not_settle_the_corporeal_interpretation_of_the_images dreamer richMan lazarus seems image body inPain atRest dream likeness immaterial distress blessed
  exact ⟨h.1,likeness _ dream,h.2⟩

end Aquinas.Prima
