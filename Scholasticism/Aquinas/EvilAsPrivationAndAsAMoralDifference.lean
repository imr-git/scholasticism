import Scholasticism.Lombard.OriginalAndActualSin
import Scholasticism.Aquinas.OneWorldByTheOrderOfItsParts

namespace Aquinas.Prima

/-- ST I. 48.1, arg. 1 The genus of bad things in the Categories. -/
theorem treating_every_logical_genus_as_a_positive_nature_turns_aristotles_bad_genus_into_a_positive_nature
    (Kind : Type)
    (bad : Kind)
    (genus positive privativeOnly : Kind → Prop)
    (classification : genus bad)
    (bridge : ∀ x, genus x → positive x)
    (difference : ∀ x, positive x → ¬ privativeOnly x)
    : positive bad ∧ ¬ privativeOnly bad := by
  have p := bridge _ classification
  exact ⟨p,difference _ p⟩

/-- ST I. 48.1, arg. 2 The difference between virtues and vices. -/
theorem a_species_differentia_yields_an_evil_nature_only_if_the_differentia_is_identified_with_the_defect_itself
    (Kind : Type)
    (viceDifference defect : Kind)
    (specific positive : Kind → Prop)
    (habit : specific viceDifference)
    (nature : ∀ f, specific f → positive f)
    (identification : viceDifference = defect)
    : positive defect ∧ ¬ (specific viceDifference ∧ ¬ positive defect) := by
  have p : positive defect := identification ▸ nature _ habit
  exact ⟨p,fun pair => pair.2 p⟩

/-- ST I. 48.1, arg. 3 Change between contraries. -/
theorem an_intermediate_and_a_return_can_exclude_the_restricted_model_of_irreversible_privations
    (Person Kind : Type)
    (person : Person)
    (earlier later : Kind)
    (bad good : Person → Kind → Prop)
    (caseGiven : bad person earlier ∧ good person later)
    (intermediate : ∃ p t, ¬ bad p t ∧ ¬ good p t)
    : (∃ p t, ¬ bad p t ∧ ¬ good p t) ∧ ¬ (∀ p t v, bad p t → ¬ good p v) := ⟨intermediate,fun h => h _ _ _ caseGiven.1 caseGiven.2⟩

/-- ST I. 48.1, arg. 4 Does a privation act. -/
theorem counting_corruption_as_efficient_action_would_make_its_attributed_source_an_existing_agent
    (Kind : Type)
    (evil : Kind)
    (corrupts acts existsAsAgent : Kind → Prop)
    (loss : corrupts evil)
    (agency : ∀ x, corrupts x → acts x)
    (existence : ∀ x, acts x → existsAsAgent x)
    : existsAsAgent evil ∧ ¬ (corrupts evil ∧ ¬ existsAsAgent evil) := by
  have e := existence _ (agency _ loss)
  exact ⟨e,fun h => h.2 e⟩

/-- ST I. 48.1, arg. 5 The beauty of the ordered whole. -/
theorem an_occasion_for_a_more_visible_good_makes_the_evil_a_positive_part_only_under_a_transfer_of_predication
    (Kind : Type)
    (contrast : Kind)
    (occasion constituent positive : Kind → Prop)
    (ordered : occasion contrast)
    (transfer : ∀ x, occasion x → constituent x)
    (completion : ∀ x, constituent x → positive x)
    : constituent contrast ∧ positive contrast := by
  have c := transfer _ ordered
  exact ⟨c,completion _ c⟩

/-- ST I. 48.1, s. c. Dionysius on evil as such. -/
theorem the_good_activity_of_a_defective_bearer_cannot_be_predicated_of_the_defect_in_the_same_respect
    (Kind : Type)
    (bearer defect : Kind)
    (hasPower effects : Kind → Prop)
    (operation : effects bearer)
    (agency : ∀ x, effects x → hasPower x)
    (lack : ¬ hasPower defect)
    : bearer ≠ defect ∧ ¬ effects defect := by
  have p := agency _ operation
  exact ⟨fun e => lack (e ▸ p),fun a => lack (agency _ a)⟩

/-- ST I. 48.1, co. Deriving privation from the account of good. -/
theorem the_convertibility_of_being_and_good_excludes_an_evil_qua_evil_as_an_independent_positive_form
    (Kind : Type)
    (being actual perfect appetible good evilAsSuch : Kind → Prop)
    (esse : ∀ x, being x ↔ actual x)
    (act : ∀ x, actual x ↔ perfect x)
    (appetite : ∀ x, perfect x ↔ appetible x)
    (account : ∀ x, appetible x ↔ good x)
    (opposition : ∀ x, evilAsSuch x → ¬ good x)
    : (∀ x, evilAsSuch x → ¬ being x) ∧ ¬ (∃ x, evilAsSuch x ∧ being x) := by
  have convert := convertibility_of_good_and_being Kind being actual perfect appetible good esse act appetite account
  have no (x : Kind) (h : evilAsSuch x) := fun e => opposition _ h ((convert x).mp e)
  exact ⟨no,fun ⟨x,h,e⟩ => no x h e⟩

/-- ST I. 48.1, ad 1 Aquinas’s historical reading of the example. -/
theorem reporting_an_opinion_as_a_logical_example_need_not_commit_its_reporter_to_its_ontology
    (Person Kind : Type)
    (speaker school : Person)
    (classification : Kind)
    (reports affirms : Person → Kind → Prop)
    (testimony : reports speaker classification ∧ affirms school classification)
    (distance : ¬ affirms speaker classification)
    : (speaker ≠ school ∧ reports speaker classification) ∧ ¬ (∀ x y, reports x y → affirms x y) := by
  have d : speaker ≠ school := fun e => distance (e.symm ▸ testimony.2)
  exact ⟨⟨d,testimony.1⟩,fun h => distance (h _ _ testimony.1)⟩

/-- ST I. 48.1, ad 1 The first opposition of possession and privation. -/
theorem contraries_can_be_grouped_by_possession_and_deficiency_without_making_the_deficiency_an_independent_genus_of_being
    (Person Kind : Type)
    (subject : Person)
    (f : Kind)
    (due has : Person → Kind → Prop)
    (classifiedByLoss : Person → Kind → Prop)
    (absent : due subject f ∧ ¬ has subject f)
    (classification : ∀ p q, due p q → ¬ has p q → classifiedByLoss p q)
    : classifiedByLoss subject f ∧ ¬ (∀ p q, classifiedByLoss p q → has p q) := by
  have c := classification _ _ absent.1 absent.2
  exact ⟨c,fun rule => absent.2 (rule _ _ c)⟩

/-- ST I. 48.1, ad 2 The chosen pleasure and the absent rule. -/
theorem the_temporal_good_actually_sought_in_intemperance_can_specify_an_act_lacking_its_due_order
    (Person Kind : Type)
    (act : Person)
    (pleasure : Kind)
    (performed conforms rightlyOrdered : Person → Prop)
    (seeks : Person → Kind → Prop)
    (deed : performed act)
    (breach : ¬ conforms act)
    (rule : ∀ x, rightlyOrdered x → conforms x)
    (object : seeks act pleasure)
    : (seeks act pleasure ∧ ¬ rightlyOrdered act) ∧ (∃ x, performed x ∧ ¬ rightlyOrdered x) := by
  have witness := Lombard.existing_act_can_lack_its_due_order act performed conforms rightlyOrdered deed breach rule
  exact ⟨⟨object,fun h => breach (rule _ h)⟩,witness⟩

/-- ST I. 48.1, ad 3 The restricted case of the prodigal. -/
theorem the_correctable_prodigal_can_lack_liberality_without_being_harmful_in_the_way_that_marks_the_wicked
    (Person Kind : Type)
    (giver : Person)
    (early late : Kind)
    (rightlyGives harms : Person → Kind → Prop)
    (initial : ¬ rightlyGives giver early ∧ ¬ harms giver early)
    (improved : rightlyGives giver late)
    : (∃ p t, ¬ rightlyGives p t ∧ ¬ harms p t) ∧ (early ≠ late ∧ ¬ (∀ p t, ¬ rightlyGives p t → harms p t)) := by
  have d : early ≠ late := fun e => initial.1 (e.symm ▸ improved)
  exact ⟨⟨giver,early,initial⟩,d,fun all => initial.2 (all _ _ initial.1)⟩

/-- ST I. 48.1, ad 4 Three senses of acting. -/
theorem formal_loss_and_the_agency_of_a_painter_do_not_satisfy_the_same_conditions_for_efficient_and_final_causes
    (Kind : Type)
    (loss : Kind)
    (formallyRemoves activeForm attractivePerfection efficient finalCause : Kind → Prop)
    (absence : formallyRemoves loss ∧ (¬ activeForm loss ∧ ¬ attractivePerfection loss))
    (power : ∀ x, efficient x → activeForm x)
    (endRule : ∀ x, finalCause x → attractivePerfection x)
    : formallyRemoves loss ∧ ¬ efficient loss ∧ ¬ finalCause loss := ⟨absence.1,fun h => absence.2.1 (power _ h),fun h => absence.2.2 (endRule _ h)⟩

/-- ST I. 48.1, ad 5 How a defect can have a place in the whole. -/
theorem a_disorder_may_be_an_occasion_of_universal_order_through_a_good_without_being_an_agent_end_or_exemplar_itself
    (Kind : Type)
    (defect : Kind)
    (connectedGood inOrder perSe efficient endRole exemplar : Kind → Prop)
    (attached : connectedGood defect)
    (order : ∀ x, connectedGood x → inOrder x)
    (direct : ∀ x, perSe x → efficient x ∨ endRole x ∨ exemplar x)
    (lack : ¬ efficient defect ∧ ¬ endRole defect ∧ ¬ exemplar defect)
    : (inOrder defect ∧ ¬ perSe defect) ∧ ¬ (∀ x, inOrder x → perSe x) := by
  have no : ¬ perSe defect := fun h => (direct _ h).elim lack.1 (fun r => r.elim lack.2.1 lack.2.2)
  have positioned := order _ attached
  exact ⟨⟨positioned,no⟩,fun rule => no (rule _ positioned)⟩

end Aquinas.Prima
