import Scholasticism.Aquinas.IndispensableMeansAndEternalChoice

namespace Aquinas.Prima

/-- ST I. 19.4, arg. 1 The sun in Dionysius. -/
theorem transferring_every_feature_of_the_suns_illumination_to_divine_goodness_would_exclude_deliberate_production
    (Kind : Type)
    (divineGiving sunlight : Kind)
    (deliberative voluntary : Kind → Prop)
    (sun : ¬ deliberative sunlight)
    (transfer : deliberative divineGiving → deliberative sunlight)
    (choice : ∀ x, voluntary x → deliberative x)
    : ¬ voluntary divineGiving := fun h => sun (transfer (choice _ h))

/-- ST I. 19.4, arg. 2 First in the order of hot things. -/
theorem the_analogy_with_fire_requires_treating_action_by_essence_and_action_by_will_as_exclusive
    (Kind : Type)
    (god : Kind)
    (firstAgent actsByEssence actsByWill : Kind → Prop)
    (first : firstAgent god)
    (firstRule : ∀ x, firstAgent x → actsByEssence x)
    (excludes : ∀ x, actsByEssence x → ¬ actsByWill x)
    : ¬ actsByWill god := excludes _ (firstRule _ first)

/-- ST I. 19.4, arg. 3 Fire, the house builder, and Augustine. -/
theorem reading_divine_goodness_as_the_kind_of_cause_by_which_fire_heats_would_exclude_willing
    (Kind : Type)
    (creation : Kind)
    (fromGoodness byNaturalNecessity byWill : Kind → Prop)
    (augustine : fromGoodness creation)
    (fireModel : ∀ x, fromGoodness x → byNaturalNecessity x)
    (exclusion : ∀ x, byNaturalNecessity x → ¬ byWill x)
    : ¬ byWill creation := exclusion _ (fireModel _ augustine)

/-- ST I. 19.4, arg. 4 One effect and one cause. -/
theorem knowledge_as_cause_excludes_will_only_if_an_effect_has_one_causal_description
    (Kind : Type)
    (knowledge will work : Kind)
    (explains : Kind → Kind → Prop)
    (direction : explains knowledge work)
    (distinctRoles : knowledge ≠ will)
    (uniqueness : ∀ x y, explains x work → explains y work → x = y)
    : ¬ explains will work := fun h => distinctRoles (uniqueness _ _ direction h)

/-- ST I. 19.4, s. c. Wisdom on what endures. -/
theorem wisdoms_question_about_persistence_links_the_continuing_existence_of_a_creature_to_divine_willing
    (Kind : Type)
    (creature : Kind)
    (persists willed : Kind → Prop)
    (wisdom : ∀ x, ¬ willed x → ¬ persists x)
    (enduring : persists creature)
    : willed creature := by
  by_contra h
  exact wisdom _ h enduring

/-- ST I. 19.4, co. First argument from the order of agents. -/
theorem an_agent_whose_end_must_be_assigned_by_an_intellect_cannot_be_first_without_intellectual_direction
    (Kind : Type)
    (god : Kind)
    (naturalOnly intellectual : Kind → Prop)
    (directs : Kind → Kind → Prop)
    (division : naturalOnly god ∨ intellectual god)
    (endGiven : ∀ x, naturalOnly x → (∃ y, directs y x))
    (first : ∀ y, ¬ directs y god)
    : intellectual god := the_first_agent_acts_by_will Kind god naturalOnly intellectual directs division endGiven first

/-- ST I. 19.4, co. Second argument from the determination of an effect. -/
theorem a_determinate_finite_effect_requires_determination_when_its_source_lacks_any_finite_natural_limit
    (Kind : Type)
    (work : Kind)
    (byNaturalNecessity intellectuallyDetermined finiteCreated unlimitedInBeing : Kind → Prop)
    (alternatives : byNaturalNecessity work ∨ intellectuallyDetermined work)
    (proportion : ∀ x, byNaturalNecessity x → unlimitedInBeing x)
    (limited : ∀ x, finiteCreated x → ¬ unlimitedInBeing x)
    (effect : finiteCreated work)
    : intellectuallyDetermined work := alternatives.resolve_left (fun h => limited _ effect (proportion _ h))

/-- ST I. 19.4, co. Third argument from the manner of preexistence. -/
theorem the_intelligible_preexistence_of_an_effect_supplies_the_form_whose_execution_requires_inclination_to_act
    (Kind : Type)
    (work : Kind)
    (preexists intelligible producedAccordingToForm executed commandedByWill : Kind → Prop)
    (effect : preexists work ∧ executed work)
    (divineMode : ∀ x, preexists x → intelligible x)
    (procession : ∀ x, intelligible x → executed x → producedAccordingToForm x)
    (inclination : ∀ x, producedAccordingToForm x → commandedByWill x)
    : intelligible work ∧ commandedByWill work := by
  have h := divineMode _ effect.1
  exact ⟨h,inclination _ (procession _ h effect.2)⟩

/-- ST I. 19.4, ad 1 What the solar comparison establishes. -/
theorem a_gift_available_to_every_capable_recipient_excludes_selective_withholding_without_excluding_choice_to_give
    (Kind : Type)
    (capable receives : Kind → Prop)
    (willsDistribution : Prop)
    (rangeRule : ∀ x, capable x → receives x)
    (intention : willsDistribution)
    : willsDistribution ∧ ¬ (∃ x, capable x ∧ ¬ receives x) := by
  refine ⟨intention,?_⟩
  rintro ⟨x,h,missing⟩
  exact missing (rangeRule _ h)

/-- ST I. 19.4, ad 2 Acting through the essence. -/
theorem identity_of_will_and_understanding_with_the_essence_permits_action_through_each
    (Kind : Type)
    (essence intellect will : Kind)
    (actsThrough : Kind → Prop)
    (identity : essence = intellect ∧ essence = will)
    (act : actsThrough essence)
    : actsThrough intellect ∧ actsThrough will := ⟨identity.1 ▸ act,identity.2 ▸ act⟩

/-- ST I. 19.4, ad 3 Why goodness explains our existence. -/
theorem goodness_can_be_the_reason_for_willing_a_creature_and_thereby_explain_its_existence
    (Kind : Type)
    (goodness work : Kind)
    (reasonForWilling : Kind → Kind → Prop)
    (willed existsAsEffect : Kind → Prop)
    (motive : reasonForWilling goodness work)
    (choice : ∀ x, reasonForWilling goodness x → willed x)
    (efficacy : ∀ x, willed x → existsAsEffect x)
    : willed work ∧ existsAsEffect work := by
  have h := choice _ motive
  exact ⟨h,efficacy _ h⟩

/-- ST I. 19.4, ad 4 Direction, command and execution. -/
theorem an_understood_form_can_be_unexecuted_while_a_directed_commanded_work_reaches_execution
    (Kind : Type)
    (plan built : Kind)
    (understood commanded powerAvailable executed : Kind → Prop)
    (unbuilt : understood plan ∧ ¬ executed plan)
    (project : understood built ∧ commanded built ∧ powerAvailable built)
    (execution : ∀ x, understood x → commanded x → powerAvailable x → executed x)
    : executed built ∧ ¬ (∀ x, understood x → executed x) := ⟨execution _ project.1 project.2.1 project.2.2,fun h => unbuilt.2 (h _ unbuilt.1)⟩

end Aquinas.Prima
