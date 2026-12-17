import Scholasticism.Aquinas.TheIntellectualSubjectAndItsActOfThinking

namespace Aquinas.Prima

/-- ST I. 54.2, arg. 1 The range of living in the two Aristotelian premises. -/
theorem the_living_beings_existence_and_one_kind_of_vital_operation_are_identified_only_if_every_way_of_living_is_that_existence
    (Kind : Type)
    (thinking existing : Kind)
    (vital : Kind → Prop)
    (life : vital thinking)
    (identification : ∀ x, vital x → x = existing)
    : thinking = existing ∧ (∀ x, vital x → x = thinking) := by
  have h := identification _ life
  exact ⟨h,fun x v => (identification x v).trans h.symm⟩

/-- ST I. 54.2, arg. 2 One formal source under two descriptions. -/
theorem different_effects_of_one_form_require_a_difference_in_respect_when_the_effect_is_fixed_by_form_and_respect
    (Person Kind : Type)
    (form : Person)
    (existence knowing : Kind)
    (result : Person → Kind → Nat)
    (differentEffects : result form existence ≠ result form knowing)
    : existence ≠ knowing ∧ ¬ (∀ x y, result form x = result form y) := by
  exact ⟨fun h => differentEffects (congrArg (result form) h),fun all => differentEffects (all _ _)⟩

/-- ST I. 54.2, s. c. Dionysius on the movements of minds. -/
theorem the_rectilinear_circular_and_spiral_motions_of_intellect_name_operations_with_a_different_account_from_being
    (Kind : Type)
    (act existence : Kind)
    (intellectualMotion : Kind → Prop)
    (dionysius : intellectualMotion act)
    (subsistence : ¬ intellectualMotion existence)
    : act ≠ existence ∧ ¬ (∀ x, x = act ↔ x = existence) := by
  have n := fun h : act = existence => subsistence (h ▸ dionysius)
  exact ⟨n,fun all => n ((all act).1 rfl)⟩

/-- ST I. 54.2, co. The transitive case. -/
theorem cutting_in_a_patient_and_the_being_of_the_cutter_can_be_distinguished_by_the_terminus_in_which_each_is_realized
    (Person Kind : Type)
    (cutter patient : Person)
    (cutting existence : Kind)
    (terminus : Kind → Person)
    (external : terminus cutting = patient)
    (subject : terminus existence = cutter)
    (different : patient ≠ cutter)
    : cutting ≠ existence ∧ terminus cutting ≠ terminus existence := by
  have no := fun e : terminus cutting = terminus existence => different (external.symm.trans (e.trans subject))
  exact ⟨fun h => no (congrArg terminus h),no⟩

/-- ST I. 54.2, co. The immanent case. -/
theorem the_openness_of_intellectual_operation_and_the_specific_determination_of_created_existence_yield_different_predicates
    (Person Kind : Type)
    (angel : Person)
    (being thinking : Person → Kind)
    (openInScope : Kind → Prop)
    (truth : openInScope (thinking angel))
    (determination : ¬ openInScope (being angel))
    : (thinking angel ≠ being angel ∧ openInScope (thinking angel)) ∧ ¬ (∀ x, openInScope x) := by
  have d := bounded_created_existence_and_intentional_scope Person Kind angel being thinking openInScope truth determination
  exact ⟨⟨d,truth⟩,fun all => determination (all _)⟩

/-- ST I. 54.2, co. Infinity in one respect and openness to being. -/
theorem the_general_object_of_sight_can_range_over_all_colours_while_leaving_other_truths_outside_its_range
    (Kind : Type)
    (colour otherTruth : Kind)
    (trueObject visible withinSight withinIntellect : Kind → Prop)
    (instances : trueObject colour ∧ visible colour ∧ trueObject otherTruth ∧ ¬ visible otherTruth)
    (sight : ∀ x, withinSight x ↔ visible x)
    (intellect : ∀ x, trueObject x → withinIntellect x)
    : (withinSight colour ∧ withinIntellect colour) ∧ (withinIntellect otherTruth ∧ ¬ withinSight otherTruth) := by
  exact ⟨⟨(sight _).2 instances.2.1,intellect _ instances.1⟩,intellect _ instances.2.2.1,fun s => instances.2.2.2 ((sight _).1 s)⟩

/-- ST I. 54.2, co. The positive conclusion about God. -/
theorem the_divine_acts_of_understanding_and_willing_coincide_with_being_under_the_pure_actuality_premise
    (Kind : Type)
    (being knowing willing : Kind)
    (potentialTo : Kind → Kind → Prop)
    (unrestricted : Kind → Prop)
    (intellectualCompletion : knowing ≠ being → potentialTo being knowing)
    (appetitiveCompletion : willing ≠ being → potentialTo being willing)
    (purity : ∀ f, ¬ potentialTo being f)
    (fullness : unrestricted being)
    : (knowing = being ∧ willing = being) ∧ (knowing = willing ∧ unrestricted knowing) := by
  have k := the_divine_act_of_understanding_is_substance Kind knowing being potentialTo intellectualCompletion purity
  have w := Classical.byContradiction (fun n => purity _ (appetitiveCompletion n))
  exact ⟨⟨k,w⟩,k.trans w.symm,k ▸ fullness⟩

/-- ST I. 54.2, ad 1 Being alive and an operation that manifests life. -/
theorem nutrition_can_manifest_life_in_a_subject_that_does_not_exercise_intellectual_activity
    (Kind : Type)
    (plant angel : Kind)
    (nourishes understands alive : Kind → Prop)
    (growth : nourishes plant ∧ ¬ understands plant)
    (mind : understands angel)
    (nutritive : ∀ x, nourishes x → alive x)
    (intellectual : ∀ x, understands x → alive x)
    : (alive plant ∧ alive angel) ∧ ¬ (∀ x, alive x → understands x) := by
  have a := nutritive _ growth.1
  exact ⟨⟨a,intellectual _ mind⟩,fun general => growth.2 (general _ a)⟩

/-- ST I. 54.2, ad 2 What one form accounts for. -/
theorem the_angels_own_essence_can_ground_its_self_knowledge_without_grounding_all_knowledge_within_its_intellectual_range
    (Kind : Type)
    (self other : Kind)
    (known throughSelf : Kind → Prop)
    (selfKnowledge : known self ∧ throughSelf self)
    (otherKnowledge : known other ∧ ¬ throughSelf other)
    : (self ≠ other ∧ throughSelf self) ∧ ¬ (∀ x, known x → throughSelf x) := by
  exact ⟨⟨fun e => otherKnowledge.2 (e ▸ selfKnowledge.2),selfKnowledge.2⟩,fun all => otherKnowledge.2 (all _ otherKnowledge.1)⟩

end Aquinas.Prima
