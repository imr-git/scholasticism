import Scholasticism.Aquinas.CognitiveReachAndReflexiveUnderstanding

namespace Aquinas.Prima

/-- ST I. 14.3, arg. 1 Augustine’s short argument on intellect. -/
theorem the_objection_from_finitude_requires_finitude_to_oneself_to_bound_the_thing_absolutely
    (Kind : Type)
    (god : Kind)
    (comprehendsSelf finiteToSelf absolutelyFinite : Kind → Prop)
    (augustine : ∀ x, comprehendsSelf x → finiteToSelf x)
    (unqualified : ∀ x, finiteToSelf x → absolutelyFinite x)
    (infinity : ¬ absolutelyFinite god)
    : ¬ comprehendsSelf god := fun h => infinity (unqualified _ (augustine _ h))

/-- ST I. 14.3, arg. 2 The measure of the divine judgment. -/
theorem the_second_objection_needs_finite_to_the_divine_knower_to_entail_finite_in_reality
    (Kind : Type)
    (god : Kind)
    (finiteToSelf judgedFinite finiteInReality : Kind → Prop)
    (reading : ∀ x, finiteToSelf x → judgedFinite x)
    (veracity : ∀ x, judgedFinite x → finiteInReality x)
    (infinity : ¬ finiteInReality god)
    : ¬ finiteToSelf god := fun h => infinity (veracity _ (reading _ h))

/-- ST I. 14.3, s. c. Two steps of the same Augustinian text. -/
theorem the_first_step_of_augustines_argument_applied_to_the_divine_intellect_yields_self_comprehension
    (Kind : Type)
    (god : Kind)
    (knowsSelf comprehendsSelf : Kind → Prop)
    (previous : knowsSelf god)
    (augustine : ∀ x, knowsSelf x → comprehendsSelf x)
    : ∃ x, x = god ∧ knowsSelf x ∧ comprehendsSelf x := ⟨god,rfl,previous,augustine _ previous⟩

/-- ST I. 14.3, co. The measure of the act and of its object. -/
theorem equal_cognitive_power_and_objective_intelligibility_meet_the_criterion_for_complete_self_knowledge
    (Person Kind : Type)
    (god : Person)
    (power actual intelligible : Person → Kind)
    (comprehends : Person → Prop)
    (knower : power god = actual god)
    (objectMeasure : intelligible god = actual god)
    (adequacy : ∀ x, power x = intelligible x → comprehends x)
    : power god = intelligible god ∧ comprehends god := by
  have h := self_comprehension_through_equal_actuality Person Kind god power actual intelligible knower objectMeasure
  exact ⟨h,adequacy _ h⟩

/-- ST I. 14.3, co. Why a probable reason falls short. -/
theorem probable_assent_to_a_demonstrable_proposition_can_fall_short_of_its_proper_knowledge
    (Person : Type)
    (learner : Person)
    (subjectKnown predicateKnown combinationKnown proves comprehends assentsProbably : Person → Prop)
    (content : subjectKnown learner ∧ predicateKnown learner ∧ combinationKnown learner)
    (assent : assentsProbably learner ∧ ¬ proves learner)
    (scientific : ∀ x, comprehends x → proves x)
    : assentsProbably learner ∧ ¬ comprehends learner := ⟨assent.1,(a_judgment_can_include_its_subject_predicate_and_composition_and_still_fall_short_of_demonstration Person learner subjectKnown predicateKnown combinationKnown proves comprehends content assent.2 scientific).2⟩

/-- ST I. 14.3, ad 1 Augustine’s ring and present act of will. -/
theorem complete_disclosure_excludes_a_hidden_aspect_without_requiring_exterior_enclosure
    (Person Kind : Type)
    (god : Person)
    (aspectOf openToSelf : Kind → Person → Prop)
    (encloses : Person → Person → Prop)
    (transparent : ∀ f, aspectOf f god → openToSelf f god)
    (independent : ∀ x, x ≠ god → ¬ encloses x god)
    : ¬ (∃ f, aspectOf f god ∧ ¬ openToSelf f god) ∧ ¬ (∃ x, x ≠ god ∧ encloses x god) := ⟨fun ⟨f,h,n⟩ => n (transparent _ h),fun ⟨x,h,e⟩ => independent _ h e⟩

/-- ST I. 14.3, ad 2 A likeness of proportion. -/
theorem the_common_proportion_of_not_exceeding_an_intellect_does_not_transmit_absolute_finitude
    (Kind : Type)
    (bounded god : Kind)
    (exceedsOwnIntellect finiteInBeing : Kind → Prop)
    (createdCase : finiteInBeing bounded ∧ ¬ exceedsOwnIntellect bounded)
    (divineCase : ¬ finiteInBeing god ∧ ¬ exceedsOwnIntellect god)
    : ¬ exceedsOwnIntellect bounded ∧ ¬ exceedsOwnIntellect god ∧ ¬ (∀ x, ¬ exceedsOwnIntellect x → finiteInBeing x) := ⟨createdCase.2,divineCase.2,fun h => divineCase.1 (h _ divineCase.2)⟩

/-- ST I. 14.4, arg. 1 An operation proceeding from an agent. -/
theorem outward_procession_entails_distinction_only_if_intellection_is_an_outward_operation
    (Kind : Type)
    (act substance : Kind)
    (proceedsFrom externalTo : Kind → Kind → Prop)
    (operation : proceedsFrom act substance)
    (exterior : ∀ x y, proceedsFrom x y → externalTo x y)
    (distinction : ∀ x y, externalTo x y → x ≠ y)
    : act ≠ substance := distinction _ _ (exterior _ _ operation)

/-- ST I. 14.4, arg. 2 Primary and secondary objects. -/
theorem ranking_all_reflection_as_secondary_would_demote_the_knowledge_of_god_under_the_proposed_identity
    (Kind : Type)
    (god act : Kind)
    (objectOfReflection secondary : Kind → Prop)
    (identification : god = act)
    (reflection : objectOfReflection act)
    (allCases : ∀ x, objectOfReflection x → secondary x)
    : secondary god := identification ▸ allCases _ reflection

/-- ST I. 14.4, arg. 3 Understanding that one understands. -/
theorem the_regress_objection_depends_on_each_step_of_reflection_having_a_fresh_object
    (Kind : Type)
    (act : Kind)
    (objectOf : Kind → Kind)
    (intellectualAct : Kind → Prop)
    (knows : intellectualAct act)
    (freshness : ∀ x, intellectualAct x → objectOf x ≠ x)
    : ¬ (objectOf act = act) := freshness _ knows

/-- ST I. 14.4, s. c. The Augustinian middle term. -/
theorem identity_of_being_wisdom_and_understanding_yields_one_substance_by_transitivity
    (Kind : Type)
    (being wisdom understanding substance : Kind)
    (simplicity : being = wisdom)
    (intellectual : wisdom = understanding)
    (metaphysical : being = substance)
    : understanding = substance := intellectual.symm.trans (simplicity.symm.trans metaphysical)

/-- ST I. 14.4, s. c. Why Augustine denies a borrowed wisdom. -/
theorem the_augustinian_argument_excludes_begotten_wisdom_as_an_external_source_of_the_fathers_wisdom
    (borrowedWisdom dependentBeing generatedByWisdom createdByWisdom : Prop)
    (identity : borrowedWisdom → dependentBeing)
    (alternatives : dependentBeing → generatedByWisdom ∨ createdByWisdom)
    (origins : ¬ generatedByWisdom ∧ ¬ createdByWisdom)
    : ¬ dependentBeing ∧ ¬ borrowedWisdom := Lombard.wisdom_begotten_by_the_father_cannot_be_the_source_of_his_being_by_either_candidate_mode borrowedWisdom dependentBeing generatedByWisdom createdByWisdom identity alternatives origins.1 origins.2

/-- ST I. 14.4, co. Four descriptions of one actuality. -/
theorem the_identity_of_knower_known_species_and_act_excludes_a_second_completion_of_the_divine_substance
    (Kind : Type)
    (act substance intellect species objectKnown : Kind)
    (potentialTo : Kind → Kind → Prop)
    (completion : act ≠ substance → potentialTo substance act)
    (pure : ∀ f, ¬ potentialTo substance f)
    (knower : intellect = substance)
    (intelligibleForm : species = intellect)
    (selfKnown : objectKnown = substance)
    : act = substance ∧ species = act ∧ objectKnown = intellect := by
  have h := the_divine_act_of_understanding_is_substance Kind act substance potentialTo completion pure
  exact ⟨h,intelligibleForm.trans (knower.trans h.symm),selfKnown.trans knower.symm⟩

/-- ST I. 14.4, ad 1 The operation remains in the knower. -/
theorem an_immanent_operation_defeats_the_rule_that_every_operation_exits_its_agent
    (Kind : Type)
    (thought : Kind)
    (operation immanent exitsAgent : Kind → Prop)
    (understanding : operation thought ∧ immanent thought)
    (distinction : ∀ x, immanent x → ¬ exitsAgent x)
    : ¬ (∀ x, operation x → exitsAgent x) := fun h => distinction _ understanding.2 (h _ understanding.1)

/-- ST I. 14.4, ad 2 The condition on secondary objects. -/
theorem the_secondary_status_of_a_nonsubsisting_act_does_not_apply_by_the_same_rule_to_a_subsisting_act
    (Kind : Type)
    (humanAct divineAct : Kind)
    (subsists secondaryOnThisGround : Kind → Prop)
    (cases : ¬ subsists humanAct ∧ subsists divineAct)
    (ground : ∀ x, secondaryOnThisGround x ↔ ¬ subsists x)
    : secondaryOnThisGround humanAct ∧ ¬ secondaryOnThisGround divineAct := ⟨(ground _).2 cases.1,fun h => (ground _).1 h cases.2⟩

/-- ST I. 14.4, ad 3 No new object at any depth of reflection. -/
theorem every_finite_iteration_of_reflection_has_the_same_object_at_the_fixed_divine_act
    (Kind : Type)
    (divineAct : Kind)
    (objectOf : Kind → Kind)
    (referentAt : Nat → Kind)
    (start : referentAt 0 = divineAct)
    (recurse : ∀ n, referentAt (n + 1) = objectOf (referentAt n))
    (fixedPoint : objectOf divineAct = divineAct)
    : ∀ n, referentAt n = divineAct := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih => exact (recurse n).trans ((congrArg objectOf ih).trans fixedPoint)

end Aquinas.Prima
