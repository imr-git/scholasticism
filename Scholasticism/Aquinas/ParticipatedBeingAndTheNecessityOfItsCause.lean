import Scholasticism.Aquinas.TheSourceOfAPersonAndTheSourceOfTheMissionsEffect

namespace Aquinas.Prima

/-- ST I. 44.1, arg. 1 The human being and whiteness. -/
theorem possibility_of_existence_without_a_cause_requires_more_than_conceiving_a_subject_without_mentioning_its_cause
    (Kind : Type)
    (whiteness causedness : Kind)
    (omitted separable : Kind → Prop)
    (conceptions : omitted whiteness ∧ omitted causedness)
    (instanceData : separable whiteness)
    : ((∀ f, omitted f → separable f) → separable causedness) ∧ (¬ separable causedness → ¬ (∀ f, omitted f → separable f)) ∧ separable whiteness := ⟨fun rule => rule _ conceptions.2,⟨fun no rule => no (rule _ conceptions.2),instanceData⟩⟩

/-- ST I. 44.1, arg. 2 The proposed condition on an efficient cause. -/
theorem the_existence_of_a_necessary_creature_refutes_universal_causation_only_if_every_caused_thing_can_fail_to_be
    (Kind : Type)
    (necessaryThing : Kind)
    (existsNecessarily canFail caused : Kind → Prop)
    (caseData : existsNecessarily necessaryThing)
    (necessity : ∀ x, existsNecessarily x → ¬ canFail x)
    (premise : ∀ x, caused x → canFail x)
    : (existsNecessarily necessaryThing ∧ ¬ caused necessaryThing) ∧ ¬ (∀ x, caused x) := by
  have no := fun c => necessity _ caseData (premise _ c)
  exact ⟨⟨caseData,no⟩,fun rule => no (rule _)⟩

/-- ST I. 44.1, arg. 3 Mathematical demonstration and an agent. -/
theorem an_agent_can_be_excluded_by_its_absence_from_a_mathematical_proof_only_if_every_cause_must_enter_that_proof
    (Kind : Type)
    (magnitude : Kind)
    (hasAgent proofUsesAgent : Kind → Prop)
    (practice : ¬ proofUsesAgent magnitude)
    (adequacy : ∀ x, hasAgent x → proofUsesAgent x)
    : ¬ hasAgent magnitude ∧ ¬ (∀ x, hasAgent x) := by
  have no := fun h => practice (adequacy _ h)
  exact ⟨no,fun general => no (general _)⟩

/-- ST I. 44.1, s. c. What falls under Paul’s all things. -/
theorem universal_derivation_in_romans_includes_every_created_good_without_treating_a_defect_as_an_additional_thing
    (Kind : Type)
    (action defect : Kind)
    (positive fromGod merePrivation : Kind → Prop)
    (act : positive action)
    (defectCase : merePrivation defect)
    (privation : ∀ x, merePrivation x → ¬ positive x)
    (witness : ∀ x, positive x → fromGod x)
    : (fromGod action ∧ ¬ positive defect) ∧ ¬ (∀ x, merePrivation x → positive x) := by
  have no := privation _ defectCase
  exact ⟨⟨witness _ act,no⟩,fun rule => no (rule _ defectCase)⟩

/-- ST I. 44.1, co. Why unreceived being is unique. -/
theorem multiplication_through_receivers_precludes_two_distinct_subsistent_instances_of_being
    (Kind : Type)
    (god : Kind)
    (subsists : Kind → Prop)
    (receives : Kind → Kind → Prop)
    (divine : subsists god)
    (unreceived : ∀ x r, subsists x → ¬ receives r x)
    (multiplicity : ∀ x y, subsists x → subsists y → x ≠ y → (∃ r, receives r x ∨ receives r y))
    : (∀ x, subsists x → x = god) ∧ ¬ (∃ x y, subsists x ∧ subsists y ∧ x ≠ y) := by
  have unique : ∀ x y, subsists x → subsists y → x = y := by
    intro x y hx hy
    apply Classical.byContradiction
    intro neq
    obtain ⟨r,difference⟩ := multiplicity x y hx hy neq
    exact difference.elim (unreceived x r hx) (unreceived y r hy)
  exact ⟨fun x h => unique _ _ h divine,fun ⟨x,y,h,k,neq⟩ => neq (unique x y h k)⟩

/-- ST I. 44.1, co. A subsistent act and a received instance. -/
theorem a_received_instance_cannot_be_the_unreceived_source_even_when_both_fall_under_the_name_of_being
    (Kind : Type)
    (god creature recipient : Kind)
    (isBeing limited : Kind → Prop)
    (receives : Kind → Kind → Prop)
    (both : isBeing god ∧ isBeing creature)
    (unreceived : ∀ k, ¬ receives k god)
    (creatureData : receives recipient creature)
    (boundary : ∀ k, limited k → (∃ r, receives r k))
    : (god ≠ creature ∧ ¬ limited god) ∧ (isBeing god ∧ isBeing creature) := by
  exact ⟨unreceived_being_is_distinguishable_from_every_received_instance_without_a_further_recipient Kind god creature recipient receives limited unreceived creatureData boundary,both⟩

/-- ST I. 44.1, co. The source of every other being. -/
theorem the_unique_subsistent_source_causes_each_participant_by_the_principle_of_received_perfection
    (Kind : Type)
    (god : Kind)
    (subsists participates : Kind → Prop)
    (receives derives : Kind → Kind → Prop)
    (divine : subsists god)
    (unreceived : ∀ x r, subsists x → ¬ receives r x)
    (multiplicity : ∀ x y, subsists x → subsists y → x ≠ y → (∃ r, receives r x ∨ receives r y))
    (distinction : ∀ x, subsists x ∨ participates x)
    (dependence : ∀ x, participates x → derives x god)
    : (∀ x, x ≠ god → participates x ∧ derives x god) ∧ (∀ x, subsists x → x = god) := by
  have unique := (multiplication_through_receivers_precludes_two_distinct_subsistent_instances_of_being Kind god subsists receives divine unreceived multiplicity).1
  have first := participated_existence_has_a_first_source Kind god subsists participates derives unique distinction dependence
  exact ⟨fun x h => ⟨(distinction x).resolve_left (fun s => h (unique _ s)),first x h⟩,unique⟩

/-- ST I. 44.1, co. Iron receiving heat from fire. -/
theorem the_maximum_in_an_order_is_explanatory_only_with_a_causal_premise_about_the_other_members
    (Kind : Type)
    (fire iron : Kind)
    (degree : Kind → Nat)
    (heats : Kind → Kind → Prop)
    (rank : degree iron < degree fire)
    (heatWitness : heats fire iron)
    : (fire ≠ iron ∧ heats fire iron) ∧ (∃ relation : Kind → Kind → Prop, ¬ relation fire iron) := by
  exact ⟨⟨fun eq => (Nat.ne_of_lt rank) (congrArg degree eq.symm),heatWitness⟩,⟨fun _ _ => False,fun h => h⟩⟩

/-- ST I. 44.1, ad 1 A consequence outside the definition. -/
theorem what_follows_from_a_received_mode_of_being_need_not_enter_the_definition_of_being_as_such
    (Kind : Type)
    (god creature : Kind)
    (being participates caused : Kind → Prop)
    (cases : being god ∧ ¬ caused god)
    (creatureData : being creature ∧ participates creature)
    (follows : ∀ x, participates x → caused x)
    : (being creature ∧ caused creature) ∧ ¬ (∀ x, being x → caused x) := ⟨⟨creatureData.1,follows _ creatureData.2⟩,fun rule => cases.2 (rule _ cases.1)⟩

/-- ST I. 44.1, ad 2 A demonstration of a necessary conclusion. -/
theorem necessary_premises_can_explain_a_necessary_conclusion_even_where_both_hold_in_every_case
    (Kind Person : Type)
    (premise conclusion : Kind)
    (holds : Kind → Person → Prop)
    (demonstrates : Kind → Kind → Prop)
    (first : ∀ w, holds premise w)
    (inference : ∀ w, holds premise w → holds conclusion w)
    (proof : demonstrates premise conclusion)
    : ((∀ w, holds conclusion w) ∧ demonstrates premise conclusion) ∧ ¬ (∀ p q, demonstrates p q → (∃ w, ¬ holds q w)) := by
  have necessary := fun w => inference w (first w)
  exact ⟨⟨necessary,proof⟩,fun law => (law _ _ proof).elim (fun w h => h (necessary w))⟩

/-- ST I. 44.1, ad 2 Necessity and the conditional about absence. -/
theorem the_conditional_about_an_absent_cause_can_hold_even_when_neither_cause_nor_effect_can_be_absent
    (Kind : Type)
    (cause effect : Kind → Prop)
    (necessaryCause : ∀ w, cause w)
    (necessaryEffect : ∀ w, effect w)
    : (∀ w, ¬ cause w → ¬ effect w) ∧ ¬ (∃ w, ¬ cause w ∨ ¬ effect w) := by
  exact ⟨fun w n => (n (necessaryCause w)).elim,fun ⟨w,absent⟩ => absent.elim (fun n => n (necessaryCause w)) (fun n => n (necessaryEffect w))⟩

/-- ST I. 44.1, ad 3 Considering a magnitude under a specified aspect. -/
theorem abstraction_in_mathematical_demonstration_is_compatible_with_dependence_in_the_existence_of_its_subject
    (Kind : Type)
    (magnitude : Kind)
    (separatedInThought separateInBeing dependsOnAgent proofUsesAgent : Kind → Prop)
    (abstraction : separatedInThought magnitude ∧ ¬ separateInBeing magnitude)
    (causal : dependsOnAgent magnitude)
    (method : ∀ x, separatedInThought x → ¬ proofUsesAgent x)
    : (dependsOnAgent magnitude ∧ ¬ proofUsesAgent magnitude) ∧ ¬ (∀ x, separatedInThought x → separateInBeing x) := ⟨⟨causal,method _ abstraction.1⟩,fun rule => abstraction.2 (rule _ abstraction.1)⟩

/-- ST I. 44.1, ad 3 A worked example from Aquinas’s commentary on Aristotle. -/
theorem the_geometric_mean_of_four_and_nine_gives_the_equal_area_by_a_numerical_demonstration

    : (6 : Nat) * 6 = 4 * 9 ∧ (6 : Nat) * 6 = 36 ∧ (4 : Nat) * 9 = 36 := by decide

end Aquinas.Prima
