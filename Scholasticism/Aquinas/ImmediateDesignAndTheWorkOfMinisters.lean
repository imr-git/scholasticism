import Scholasticism.Aquinas.ProvidenceOverIndividualsAndParticularCauses

namespace Aquinas.Prima

/-- ST I. 22.3, arg. 1 Royal ministers. -/
theorem the_presence_of_royal_ministers_excludes_direct_planning_only_if_delegation_displaces_the_rulers_knowledge
    (Kind : Type)
    (act : Kind)
    (ministerExecutes initiallyPlanned : Kind → Prop)
    (office : ministerExecutes act)
    (displacement : ∀ a, ministerExecutes a → ¬ initiallyPlanned a)
    : ¬ (∀ a, initiallyPlanned a) := fun all => displacement _ office (all _)

/-- ST I. 22.3, arg. 2 Can a secondary agent bring its effect to a good?. -/
theorem a_real_secondary_cause_would_exclude_direct_provision_only_if_each_event_could_have_just_one_source_of_order
    (Person Kind : Type)
    (cause : Kind)
    (work : Person)
    (effects : Kind → Person → Prop)
    (directlyPlanned : Person → Prop)
    (agency : effects cause work)
    (exclusion : ∀ a x, directlyPlanned x → ¬ effects a x)
    : ¬ directlyPlanned work := fun h => exclusion _ _ h agency

/-- ST I. 22.3, arg. 3 When ignorance is better for a person. -/
theorem an_opportunity_cost_for_finite_attention_cannot_exclude_divine_knowledge_without_a_transfer_to_the_divine_knower
    (Kind : Type)
    (object : Kind)
    (harmfulToAttend knowsGod directlyProvides : Kind → Prop)
    (finite : harmfulToAttend object)
    (transfer : ∀ x, harmfulToAttend x → ¬ knowsGod x)
    (requirement : ∀ x, directlyProvides x → knowsGod x)
    : ¬ directlyProvides object := fun h => transfer _ finite (requirement _ h)

/-- ST I. 22.3, s. c. Who appointed another over the earth?. -/
theorem job_and_gregory_exclude_a_replacement_for_the_creators_government_of_the_world
    (Kind : Type)
    (world : Kind)
    (createdByGod ruledByGod independentSubstitute : Kind → Prop)
    (creation : createdByGod world)
    (gregory : ∀ x, createdByGod x → ruledByGod x)
    (independence : ∀ x, ruledByGod x → ¬ independentSubstitute x)
    : ruledByGod world ∧ ¬ independentSubstitute world := ⟨gregory _ creation,independence _ (gregory _ creation)⟩

/-- ST I. 22.3, co. A secondary cause endowed with the dignity of causing. -/
theorem the_created_agents_capacity_for_a_particular_work_can_be_planned_in_the_very_order_it_executes
    (Person Kind : Type)
    (isEffect inPlan : Person → Prop)
    (granted achieves : Kind → Person → Prop)
    (universal : ∀ x, isEffect x → inPlan x)
    (agency : ∃ c x, isEffect x ∧ granted c x)
    (power : ∀ c x, granted c x → achieves c x)
    : (∃ x c, inPlan x ∧ granted c x ∧ achieves c x) ∧ ¬ (∀ x c, inPlan x → ¬ achieves c x) := by
  obtain ⟨x,c,p,g,e⟩ := direct_planning_and_mediated_execution Person Kind isEffect inPlan granted achieves universal agency power
  exact ⟨⟨x,c,p,g,e⟩,fun r => r x c p e⟩

/-- ST I. 22.3, co. The threefold account transmitted by Nemesius. -/
theorem dependence_of_the_two_lower_providences_on_the_first_does_not_identify_their_distinct_assignments
    (Person Kind : Type)
    (universal individual action : Person)
    (first heavenly daemon : Kind)
    (entrusted : Kind → Person → Prop)
    (appointedBy : Kind → Kind → Prop)
    (office : entrusted first universal ∧ entrusted heavenly individual ∧ entrusted daemon action)
    (origin : appointedBy heavenly first ∧ appointedBy daemon first)
    : (∃ p, appointedBy p first ∧ entrusted p individual) ∧ (∃ p, appointedBy p first ∧ entrusted p action) ∧ entrusted first universal := ⟨⟨heavenly,origin.1,office.2.1⟩,⟨daemon,origin.2,office.2.2⟩,office.1⟩

/-- ST I. 22.3, ad 1 The ruler’s knowledge of his minister’s work. -/
theorem a_ruler_who_plans_the_work_executed_by_a_minister_has_no_defect_of_ignorance_on_that_account
    (Kind : Type)
    (work : Kind)
    (assigned knowsInDetail doneByMinister : Kind → Prop)
    (detail : knowsInDetail work)
    (appointment : assigned work)
    (completion : ∀ x, assigned x → doneByMinister x)
    : ¬ (∀ x, doneByMinister x → ¬ knowsInDetail x) := fun r => r _ (completion _ appointment) detail

/-- ST I. 22.3, ad 2 Which part of providence a secondary cause executes. -/
theorem direct_design_and_created_execution_have_a_common_witness_in_the_same_effect
    (Person Kind : Type)
    (isEffect inPlan : Person → Prop)
    (granted achieves : Kind → Person → Prop)
    (universal : ∀ x, isEffect x → inPlan x)
    (agency : ∃ c x, isEffect x ∧ granted c x)
    (power : ∀ c x, granted c x → achieves c x)
    : ∃ e, inPlan e ∧ (∃ c, achieves c e) := by
  obtain ⟨e,c,p,_,w⟩ := (the_created_agents_capacity_for_a_particular_work_can_be_planned_in_the_very_order_it_executes Person Kind isEffect inPlan granted achieves universal agency power).1
  exact ⟨e,p,c,w⟩

/-- ST I. 22.3, ad 3 Two disadvantages of attending to evil. -/
theorem neither_divided_attention_nor_moral_corruption_excludes_an_object_from_a_single_immutable_divine_act_of_knowing
    (Kind : Type)
    (low : Kind)
    (displaces corrupts unsuitableForThoseReasons : Kind → Prop)
    (vision : ¬ displaces low)
    (goodness : ¬ corrupts low)
    (grounds : ∀ x, unsuitableForThoseReasons x → displaces x ∨ corrupts x)
    : ¬ unsuitableForThoseReasons low := fun h => (grounds _ h).elim vision goodness

end Aquinas.Prima
